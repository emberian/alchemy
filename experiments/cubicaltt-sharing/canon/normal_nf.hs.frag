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
    a :/\: b -> rnF a :/\: rnF b
    a :\/: b -> rnF a :\/: rnF b
    _ -> phi
  sys (Sys ws) = Sys [ (Map.mapKeys (rnN r) f, g w) | (f,w) <- ws ]
  under j (Sys ws) = let r' = (j,l):r
                     in Sys [ (Map.mapKeys (rnN r') f, normalNF ns r' (d+1) w) | (f,w) <- ws ]

