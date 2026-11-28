#!/usr/bin/env python3
"""Rewrites upstream Eval.hs and Main.hs in place to route the nominal
operations, the Kan operations and readback through Canon.  Every edit
asserts that its anchor occurs exactly once."""
import re, sys

def sub1(s, old, new):
    assert s.count(old) == 1, (s.count(old), old)
    return s.replace(old, new)

def dedent(block):
    out = []
    for line in block.split("\n"):
        out.append(line[2:] if line.startswith("  ") else line)
    return "\n".join(out)


# --- Connections: the switch, supports, and support-relative fresh names --------
c = open("Connections.hs").read()
c = sub1(c, "class Nominal a where\n", "class Nominal a where\n  supp   :: a -> [Name]\n")
c = sub1(c, "fresh :: Nominal a => a -> Name\nfresh _ = gensym [] -- . support\n",
    "-- With the tables on, a fresh name is the first generated name above the\n"
    "-- support of the argument, so equal problems choose equal names.\n"
    "fresh :: Nominal a => a -> Name\n"
    "fresh x | canonOn x = leastAbove (supp x)\n"
    "        | otherwise = gensym []\n"
    "\n"
    "leastAbove :: [Name] -> Name\n"
    "leastAbove ns = Gen (1 + maximum (-1 : [ n | Gen n <- ns ]))\n"
    "\n"
    "{-# NOINLINE canonFlag #-}\n"
    "canonFlag :: IORef Bool\n"
    "canonFlag = unsafePerformIO (newIORef False)\n"
    "setCanon :: Bool -> IO ()\n"
    "setCanon = writeIORef canonFlag\n"
    "{-# NOINLINE canonOn #-}\n"
    "canonOn :: a -> Bool\n"
    "canonOn _ = unsafeDupablePerformIO (readIORef canonFlag)\n"
    "\n"
    "-- Second switch: evaluate as upstream, intern only the normal form.\n"
    "{-# NOINLINE nfFlag #-}\n"
    "nfFlag :: IORef Bool\n"
    "nfFlag = unsafePerformIO (newIORef False)\n"
    "setNF :: Bool -> IO ()\n"
    "setNF = writeIORef nfFlag\n"
    "{-# NOINLINE nfOn #-}\n"
    "nfOn :: a -> Bool\n"
    "nfOn _ = unsafeDupablePerformIO (readIORef nfFlag)\n")
for inst, line in [
    ("instance Nominal (Nameless a) where\n", "  supp _ = []\n"),
    ("instance Nominal () where\n", "  supp _ = []\n"),
    ("instance (Nominal a, Nominal b) => Nominal (a, b) where\n", "  supp (a,b) = supp a ++ supp b\n"),
    ("instance (Nominal a, Nominal b, Nominal c) => Nominal (a, b, c) where\n", "  supp (a,b,c) = supp a ++ supp b ++ supp c\n"),
    ("instance (Nominal a, Nominal b, Nominal c, Nominal d) =>\n         Nominal (a, b, c, d) where\n", "  supp (a,b,c,d) = supp a ++ supp b ++ supp c ++ supp d\n"),
    ("instance (Nominal a, Nominal b, Nominal c, Nominal d, Nominal e) =>\n         Nominal (a, b, c, d, e) where\n", "  supp (a,b,c,d,e) = supp a ++ supp b ++ supp c ++ supp d ++ supp e\n"),
    ("instance (Nominal a, Nominal b, Nominal c, Nominal d, Nominal e, Nominal h) =>\n         Nominal (a, b, c, d, e, h) where\n", "  supp (a,b,c,d,e,h) = supp a ++ supp b ++ supp c ++ supp d ++ supp e ++ supp h\n"),
    ("instance Nominal a => Nominal [a]  where\n", "  supp = concatMap supp\n"),
    ("instance Nominal a => Nominal (Maybe a)  where\n", "  supp = maybe [] supp\n"),
    ("instance Nominal Formula where\n", "  supp = supportFormula\n"),
    ("instance Nominal a => Nominal (System a) where\n", "  supp s = concatMap Map.keys (keys s) ++ supp (elems s)\n"),
]:
    c = sub1(c, inst, inst + line)
open("Connections.hs", "w").write(c)

src = open("Eval.hs").read()
src = sub1(src, "import Connections\nimport CTT\n", "import Connections\nimport CTT\nimport Canon\n")

src = sub1(src, "instance Nominal Ctxt where\n", "instance Nominal Ctxt where\n  supp _ = []\n")
src = sub1(src, "instance Nominal Env where\n", "instance Nominal Env where\n  supp (Env (_,vs,fs,_)) = supp (vs,fs)\n")
# --- Nominal Val instance -----------------------------------------------------
start = src.index("instance Nominal Val where\n")
end = src.index("-----------------------------------------------------------------------\n-- The evaluator")
body = src[start + len("instance Nominal Val where\n"):end]
body = dedent(body)
body = sub1(body, "\noccurs x v = case v of\n", "\noccursRaw :: Name -> Val -> Bool\noccursRaw x v = case v of\n")
body = sub1(body, "\nact b u (i, phi)\n", "\nactRaw :: Bool -> Val -> (Name,Formula) -> Val\nactRaw b u (i, phi)\n")
# binder capture: count it, do what upstream does
old_plam = "       VPLam j v | j == i -> u\n                 | otherwise -> VPLam j (act b v (i,phi))\n"
assert body.count(old_plam) == 2, body.count(old_plam)
body = body.replace(old_plam,
    "       VPLam j v | j == i -> u\n"
    "                 | j `occurs` phi -> noteCapture (VPLam j (act b v (i,phi)))\n"
    "                 | otherwise -> VPLam j (act b v (i,phi))\n")
# swap: one level, with the recursion as a parameter
sw_start = body.index("-- This increases efficiency as it won't trigger computation.\nswap u ij@(i,j)")
sw = body[sw_start:]
body = body[:sw_start]
m = re.search(r"    swapVal u ij = case u of\n", sw)
cases = sw[m.end():]
cases = cases.replace("swapVal ", "rec ")
cases = "\n".join(l[4:] if l.startswith("    ") else l for l in cases.split("\n"))
swap_new = (
    "swapRaw :: Val -> (Name,Name) -> Val\n"
    "swapRaw u ij@(i,j)\n"
    "  | not (i `occurs` u) = u\n"
    "  | otherwise = swapValR u ij\n"
    "\n"
    "swapValR :: Val -> (Name,Name) -> Val\n"
    "swapValR u ij = swapValG swapValR u ij\n"
    "\n"
    "swapValG :: (Val -> (Name,Name) -> Val) -> Val -> (Name,Name) -> Val\n"
    "swapValG rec u ij = case u of\n" + cases)
canon_defs = '''instance Nominal Val where
  supp v = sNs (summOf v)
  occurs x v | canonOn v = x `elem` sNs (summOf v)
             | otherwise = occursRaw x v
  act b u iphi | canonOn u = actC b u iphi
               | otherwise = actRaw b u iphi
  swap u ij | canonOn u = swapC u ij
            | otherwise = swapRaw u ij

-- A substitution on an interned value: the identity off its support, and
-- otherwise computed once per alpha-class of (value, name, formula).
actC :: Bool -> Val -> (Name,Formula) -> Val
actC b u0 (i,phi) =
  let (u,s) = internS u0
  in if i `notElem` sNs s then u
     else memoV (if b then 101 else 102) (IV s : IN i : formItems phi)
                (actRaw b (avoid u (i,phi)) (i,phi))

-- Names are chosen relative to supports, so a binder met on the way down can
-- coincide with a name of the formula being substituted: rename it first.
avoid :: Val -> (Name,Formula) -> Val
avoid u (i,phi) = case u of
  VPLam j v | hit j -> let k = fresh (Atom i,phi,u) in VPLam k (v `swap` (j,k))
  VHComp j a w ws | hit j -> let k = fresh (Atom i,phi,u) in VHComp k a w (ws `swap` (j,k))
  VComp j a w ws | hit j -> let k = fresh (Atom i,phi,u)
                            in VComp k (a `swap` (j,k)) w (ws `swap` (j,k))
  _ -> u
 where hit j = j /= i && j `occurs` phi

swapC :: Val -> (Name,Name) -> Val
swapC u0 ij@(i,j) =
  let (u,s) = internS u0
  in if i `notElem` sNs s then u
     else memoV 103 [IV s, IN i, IN j] (swapValG swap u ij)

'''
src = src[:start] + canon_defs + body + swap_new + src[end:]

# --- hcomp ---------------------------------------------------------------------
src = sub1(src,
    "hcomp i a u us | eps `member` us = (us ! eps) `face` (i ~> 1)\nhcomp i a u us = case a of\n",
    "hcomp i a u us | eps `member` us = (us ! eps) `face` (i ~> 1)\n"
    "hcomp i a u us | canonOn a = hcompC i a u us\n"
    "               | otherwise = hcompRaw i a u us\n"
    "\n"
    "-- i is bound in the tubes only.\n"
    "hcompC :: Name -> Val -> Val -> System Val -> Val\n"
    "hcompC i a0 u0 us0 =\n"
    "  let (a,sa) = internS a0\n"
    "      (u,su) = internS u0\n"
    "      (us,ius) = sysItems us0\n"
    "      k = leastAbove (itemNames [IV sa, IV su, IB i ius])\n"
    "  in memoV 104 [IV sa, IV su, IB i ius]\n"
    "       (if k == i then hcompRaw i a u us else hcompRaw k a u (us `swap` (i,k)))\n"
    "\n"
    "hcompRaw :: Name -> Val -> Val -> System Val -> Val\n"
    "hcompRaw i a u us = case a of\n")

# --- comp ----------------------------------------------------------------------
src = sub1(src,
    "comp i a u us | eps `member` us = (us ! eps) `face` (i ~> 1)\ncomp i a u us = case a of\n",
    "comp i a u us | eps `member` us = (us ! eps) `face` (i ~> 1)\n"
    "comp i a u us | canonOn u = compC i a u us\n"
    "              | otherwise = compRaw i a u us\n"
    "\n"
    "-- i is bound in the type and in the tubes.\n"
    "compC :: Name -> Val -> Val -> System Val -> Val\n"
    "compC i a0 u0 us0 =\n"
    "  let (a,sa) = internS a0\n"
    "      (u,su) = internS u0\n"
    "      (us,ius) = sysItems us0\n"
    "      k = leastAbove (itemNames [IV su, IB i (IV sa : ius)])\n"
    "  in memoV 105 [IV su, IB i (IV sa : ius)]\n"
    "       (if k == i then compRaw i a u us else compRaw k (a `swap` (i,k)) u (us `swap` (i,k)))\n"
    "\n"
    "compRaw :: Name -> Val -> Val -> System Val -> Val\n"
    "compRaw i a u us = case a of\n")

# --- trans (covers transGlue, transHCompU, transPath, ...) ---------------------
src = sub1(src,
    "trans _ (Dir One) u = u\ntrans (VPLam i a) phi u = case a of\n",
    "trans _ (Dir One) u = u\n"
    "trans a phi u | canonOn u = let (a',sa) = internS a\n"
    "                                (u',su) = internS u\n"
    "                                k = leastAbove (sNs sa ++ sNs su ++ supportFormula phi)\n"
    "                                line = case a' of\n"
    "                                  VPLam i b | i /= k -> VPLam k (b `swap` (i,k))\n"
    "                                  _ -> a'\n"
    "                            in memoV 106 (IV sa : IV su : formItems phi) (transRaw line phi u')\n"
    "              | otherwise = transRaw a phi u\n"
    "\n"
    "transRaw :: Val -> Formula -> Val -> Val\n"
    "transRaw (VPLam i a) phi u = case a of\n")

# --- readback ------------------------------------------------------------------
start = src.index("instance Normal Val where\n  normal ns v = case v of\n")
end = src.index("instance Normal (Nameless a) where")
body = src[start + len("instance Normal Val where\n"):end]
body = dedent(body)
body = sub1(body, "normal ns v = case v of\n", "normalRaw :: [String] -> Val -> Val\nnormalRaw ns v = case v of\n")
src = src[:start] + '''instance Normal Val where
  normal ns v | canonOn v = let (v',s) = internS v
                            in memoV 107 (IV s : map (II . hashStr) ns) (normalRaw ns v')
              | nfOn v = normalNF ns [] 0 v
              | otherwise = normalRaw ns v

-- Readback for the unmodified evaluator that keeps only the alpha-classes of
-- the normal form.  Each dimension binder is renamed to its depth on the way
-- down and each finished node is interned, so the unshared value tree the
-- evaluator produces can be collected behind the traversal.
normalNF :: [String] -> [(Name,Name)] -> Int -> Val -> Val
normalNF ns r d v = intern $ case v of
  VU -> VU
  Ter (Lam x t u) e ->
    let w = eval e t
        x'@(VVar n _) = mkVarNice ns x w
    in VLam n (g w) (normalNF (n:ns) r d (eval (upd (x,x') e) u))
  Ter (PLam i u) e ->
    let j = fresh ()
    in VPLam l (normalNF ns ((j,l):r) (d+1) (eval (sub (i,Atom j) e) u))
  Ter t (Env (rho,vs,fs,os)) -> Ter t (Env (rho, map g vs, map (fromDNF . dnf . rnF) fs, os))
  VPi a b -> VPi (g a) (g b)
  VSigma a b -> VSigma (g a) (g b)
  VPair a b -> VPair (g a) (g b)
  VCon c us -> VCon c (map g us)
  VPCon c a us phis -> VPCon c (g a) (map g us) (map rnF phis)
  VPathP a u0 u1 -> VPathP (g a) (g u0) (g u1)
  VPLam i u -> VPLam l (normalNF ns ((i,l):r) (d+1) u)
  VTrans a phi u -> VTrans (g a) (fromDNF (dnf (rnF phi))) (g u)
  VHComp j a u vs -> VHComp l (g a) (g u) (under j vs)
  VComp j a u vs -> VComp l (normalNF ns ((j,l):r) (d+1) a) (g u) (under j vs)
  VGlue a ts -> VGlue (g a) (sys ts)
  VGlueElem a ts -> VGlueElem (g a) (sys ts)
  VUnGlueElem u a ts -> VUnGlueElem (g u) (g a) (sys ts)
  VUnGlueElemU u a ts -> VUnGlueElemU (g u) (g a) (sys ts)
  VHCompU a ts -> VHCompU (g a) (sys ts)
  VVar x t -> VVar x (g t)
  VFst t -> VFst (g t)
  VSnd t -> VSnd (g t)
  VSplit a b -> VSplit (g a) (g b)
  VApp a b -> VApp (g a) (g b)
  VAppFormula a phi -> VAppFormula (g a) (fromDNF (dnf (rnF phi)))
  _ -> v
 where
  l = Gen (-1 - d)
  g = normalNF ns r d
  rnN r' i = maybe i id (lookup i r')
  rnF phi = case phi of
    Atom i -> Atom (rnN r i)
    NegAtom i -> NegAtom (rnN r i)
    a :/\\: b -> rnF a :/\\: rnF b
    a :\\/: b -> rnF a :\\/: rnF b
    _ -> phi
  sys (Sys ws) = Sys [ (Map.mapKeys (rnN r) f, g w) | (f,w) <- ws ]
  under j (Sys ws) = let r' = (j,l):r
                     in Sys [ (Map.mapKeys (rnN r') f, normalNF ns r' (d+1) w) | (f,w) <- ws ]

''' + body + src[end:]

# --- fresh-name sites: fillers, extend ------------------------------------------
src = sub1(src,
    "hfill i a u us = hcomp j a u (insertSystem (i ~> 0) u $ us `conj` (i,j))\n",
    "hfill i a u us | canonOn a = let (a',sa) = internS a\n"
    "                                 (u',su) = internS u\n"
    "                                 (us',ius) = sysItems us\n"
    "                             in memoV 109 (IN i : IV sa : IV su : ius) (hfillRaw i a' u' us')\n"
    "               | otherwise = hfillRaw i a u us\n"
    "\n"
    "hfillRaw :: Name -> Val -> Val -> System Val -> Val\n"
    "hfillRaw i a u us = hcomp j a u (insertSystem (i ~> 0) u $ us `conj` (i,j))\n")
src = sub1(src,
    "fill i a u ts = comp j (a `conj` (i,j)) u (insertSystem (i ~> 0) u (ts `conj` (i,j)))\n",
    "fill i a u ts | canonOn u = let (a',sa) = internS a\n"
    "                                (u',su) = internS u\n"
    "                                (ts',its) = sysItems ts\n"
    "                            in memoV 110 (IN i : IV sa : IV su : its) (fillRaw i a' u' ts')\n"
    "              | otherwise = fillRaw i a u ts\n"
    "\n"
    "fillRaw :: Name -> Val -> Val -> System Val -> Val\n"
    "fillRaw i a u ts = comp j (a `conj` (i,j)) u (insertSystem (i ~> 0) u (ts `conj` (i,j)))\n")
src = sub1(src,
    "transFill i a phi u = trans (VPLam j (a `conj` (i,j))) (phi `orFormula` NegAtom i) u\n",
    "transFill i a phi u | canonOn u = let (a',sa) = internS a\n"
    "                                      (u',su) = internS u\n"
    "                                  in memoV 111 (IN i : IV sa : IV su : formItems phi) (transFillRaw i a' phi u')\n"
    "                    | otherwise = transFillRaw i a phi u\n"
    "\n"
    "transFillRaw :: Name -> Val -> Formula -> Val -> Val\n"
    "transFillRaw i a phi u = trans (VPLam j (a `conj` (i,j))) (phi `orFormula` NegAtom i) u\n")
src = sub1(src,
    "extend b q ts = hcomp i b (fstVal q) ts'\n",
    "extend b q ts | canonOn b = let (b',sb) = internS b\n"
    "                                (q',sq) = internS q\n"
    "                                (ts1,its) = sysItems ts\n"
    "                            in memoV 112 (IV sb : IV sq : its) (extendRaw b' q' ts1)\n"
    "              | otherwise = extendRaw b q ts\n"
    "\n"
    "extendRaw :: Val -> Val -> System Val -> Val\n"
    "extendRaw b q ts = hcomp i b (fstVal q) ts'\n")

# --- eval: Kan terms and closure bodies, keyed on (term, the bindings it reads) --
src = sub1(src,
    "eval :: Env -> Ter -> Val\neval rho@(Env (_,_,_,Nameless os)) v = case v of\n",
    "eval :: Env -> Ter -> Val\n"
    "eval rho v | canonOn v = case v of\n"
    "               HComp{} -> evalM rho v\n"
    "               HFill{} -> evalM rho v\n"
    "               Comp{}  -> evalM rho v\n"
    "               Fill{}  -> evalM rho v\n"
    "               Trans{} -> evalM rho v\n"
    "               _       -> evalRaw rho v\n"
    "           | otherwise = evalRaw rho v\n"
    "\n"
    "evalM :: Env -> Ter -> Val\n"
    "evalM rho t | canonOn t = let (k,rho',its) = envItems False t rho\n"
    "                          in memoV 108 (II k : its) (evalRaw rho' t)\n"
    "            | otherwise = evalRaw rho t\n"
    "\n"
    "evalRaw :: Env -> Ter -> Val\n"
    "evalRaw rho@(Env (_,_,_,Nameless os)) v = case v of\n")
src = sub1(src,
    "app :: Val -> Val -> Val\napp u v = case (u,v) of\n",
    "app :: Val -> Val -> Val\n"
    "app u v | canonOn u = case u of\n"
    "            Ter (Lam \"_\" _ t) e -> evalM e t\n"
    "            Ter (Lam x _ t) e   -> evalM (upd (x,v) e) t\n"
    "            Ter Split{} _ -> case v of\n"
    "              VCon{}   -> appSplit u v\n"
    "              VPCon{}  -> appSplit u v\n"
    "              VHComp{} -> appSplit u v\n"
    "              _        -> appRaw u v\n"
    "            _ -> appRaw u v\n"
    "        | otherwise = appRaw u v\n"
    "\n"
    "appSplit :: Val -> Val -> Val\n"
    "appSplit u v = let (u',su) = internS u\n"
    "                   (v',sv) = internS v\n"
    "               in memoV 113 [IV su, IV sv] (appRaw u' v')\n"
    "\n"
    "appRaw :: Val -> Val -> Val\n"
    "appRaw u v = case (u,v) of\n")
src = sub1(src, "(Ter (PLam i u) rho) @@ phi = eval (sub (i,toFormula phi) rho) u\n",
                "(Ter (PLam i u) rho) @@ phi = evalM (sub (i,toFormula phi) rho) u\n")
src = sub1(src, "(Ter (PLam i t) rho) @@@ j = eval (sub (i, Atom j) rho) t\n",
                "(Ter (PLam i t) rho) @@@ j = evalM (sub (i, Atom j) rho) t\n")

# --- names that upstream takes from a global counter ----------------------------
n = src.count("fresh ()")
assert n >= 9, n
a = src.index("evalRaw :: Env -> Ter -> Val\n"); b = src.index("evals :: Env -> [(Ident,Ter)] -> [(Ident,Val)]")
seg = src[a:b]; assert seg.count("fresh ()") == 8, seg.count("fresh ()")
src = src[:a] + seg.replace("fresh ()", "freshIn rho v") + src[b:]
src = sub1(src, "evalRaw :: Env -> Ter -> Val\n",
    "freshIn :: Env -> Ter -> Name\n"
    "freshIn rho t | canonOn t = leastAbove (envNames t rho)\n"
    "              | otherwise = fresh ()\n"
    "\n"
    "evalRaw :: Env -> Ter -> Val\n")
src = sub1(src, "  Ter (PLam i u) e   ->\n    let j = fresh ()\n", "  Ter t@(PLam i u) e   ->\n    let j = freshIn e t\n")
src = sub1(src, "transPath (VPLam i (VPathP p v0 v1)) phi u =\n  let j = fresh (Atom i,phi,u)\n",
                "transPath l@(VPLam i (VPathP p v0 v1)) phi u =\n  let j = fresh (Atom i,l,phi,u)\n")
n = src.count("j = fresh (eq,b,as)\n")
assert n == 3, n
src = src.replace("j = fresh (eq,b,as)\n", "j = fresh (Atom i,eq,b,as)\n")

# --- values pushed under a binder they did not come with -------------------------
src = sub1(src,
    "appSplit u v = let (u',su) = internS u\n"
    "                   (v',sv) = internS v\n"
    "               in memoV 113 [IV su, IV sv] (appRaw u' v')\n",
    "appSplit u v = let (u',su) = internS u\n"
    "                   (v',sv) = internS v\n"
    "                   v2 = case v' of\n"
    "                     VHComp j a w ws | j `elem` sNs su ->\n"
    "                       let k = fresh (u',v') in VHComp k a w (ws `swap` (j,k))\n"
    "                     _ -> v'\n"
    "               in memoV 113 [IV su, IV sv] (appRaw u' v2)\n")
src = sub1(src,
    "            _ -> appRaw u v\n        | otherwise = appRaw u v\n",
    "            VHComp i a@VPi{} u0 us | i `occurs` v ->\n"
    "              let k = fresh (u,v) in appRaw (VHComp k a u0 (us `swap` (i,k))) v\n"
    "            VComp j a@VPi{} li0 ts | j `occurs` v ->\n"
    "              let k = fresh (u,v) in appRaw (VComp k (a `swap` (j,k)) li0 (ts `swap` (j,k))) v\n"
    "            VTrans (VPLam i a@VPi{}) phi u0 | i `occurs` v ->\n"
    "              let k = fresh (u,v) in appRaw (VTrans (VPLam k (a `swap` (i,k))) phi u0) v\n"
    "            _ -> appRaw u v\n        | otherwise = appRaw u v\n")
src = sub1(src,
    "transHSum a phi v@VHComp{} = transHSumHComp a phi v\n",
    "transHSum a phi v@(VHComp j b w ws)\n"
    "  | canonOn a, j `occurs` (a,phi) = let k = fresh (a,phi,v)\n"
    "                                    in transHSumHComp a phi (VHComp k b w (ws `swap` (j,k)))\n"
    "  | otherwise = transHSumHComp a phi v\n")
open("Eval.hs", "w").write(src)

# --- Main: switch the tables on for the command, report afterwards -------------
m = open("Main.hs").read()
m = sub1(m, "import Observe (observe)\n", "import Observe (observe)\nimport Canon (canonReport)\nimport Connections (setCanon, setNF)\n")
m = sub1(m,
    "                let e = mod $ E.eval (TC.env tenv) body\n",
    "                canon <- liftIO $ lookupEnv \"CUBICAL_CANON\"\n"
    "                liftIO $ setCanon (canon == Just \"1\")\n"
    "                liftIO $ setNF (canon == Just \"nf\")\n"
    "                let e = mod $ E.eval (TC.env tenv) body\n")
m = sub1(m,
    "                stop <- liftIO getCurrentTime\n",
    "                liftIO $ when (canon /= Nothing) canonReport\n"
    "                liftIO $ setCanon False\n"
    "                liftIO $ setNF False\n"
    "                stop <- liftIO getCurrentTime\n")
open("Main.hs", "w").write(m)
print("patched")
