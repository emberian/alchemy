#!/usr/bin/env python3
"""Makes the observer linear in the size of an interned normal form: the
record of a node is reused for every occurrence that sees the same binder
positions.  The records written are the ones the unmemoised observer writes."""
def sub1(s, old, new):
    assert s.count(old) == 1, (s.count(old), old)
    return s.replace(old, new)
s = open("Observe.hs").read()
s = sub1(s, "import System.Mem.StableName\n",
         "import System.Mem.StableName\nimport System.Environment (lookupEnv)\nimport Canon (summOf, Summ(..))\n")
s = sub1(s, "  trees <- evaluate (countHComp value)\n",
    "  canon <- lookupEnv \"CUBICAL_CANON\"\n"
    "  let shared = canon /= Nothing\n"
    "  counts <- newIORef I.empty\n"
    "  let count v = do\n"
    "        v' <- evaluate v\n"
    "        sn <- makeStableName v'\n"
    "        m <- readIORef counts\n"
    "        case I.lookup (hashStableName sn) m >>= lookup sn of\n"
    "          Just n -> pure n\n"
    "          Nothing -> do\n"
    "            let (own,kids) = hcompKids v'\n"
    "            ns <- mapM count kids\n"
    "            let !n = own + sum ns :: Integer\n"
    "            modifyIORef' counts (I.insertWith (++) (hashStableName sn) [(sn,n)])\n"
    "            pure n\n"
    "  trees <- if shared then count value else pure (toInteger (countHComp value))\n"
    "  seen <- newIORef I.empty\n")
a = s.index("      go ns ds v = do\n"); b = s.index("  root <- go [] [] value\n")
body = s[a:b]
head, rest = body.split("\n", 1)
rest = rest.replace("go ns ", "goM ns ").replace("go (x:ns) ", "goM (x:ns) ")
memo = (
    "      goM ns ds v\n"
    "        | not shared = go ns ds v\n"
    "        | otherwise = do\n"
    "            v' <- evaluate v\n"
    "            sn <- makeStableName v'\n"
    "            let key = (ns, map (dimension ds) (sNs (summOf v')))\n"
    "                h = hashStableName sn\n"
    "            m <- readIORef seen\n"
    "            case I.lookup h m >>= lookup (sn,key) of\n"
    "              Just i -> pure i\n"
    "              Nothing -> do\n"
    "                i <- go ns ds v'\n"
    "                modifyIORef' seen (I.insertWith (++) h [((sn,key),i)])\n"
    "                pure i\n")
s = s[:a] + memo + head + "\n" + rest + s[b:]
s = sub1(s, "  root <- go [] [] value\n", "  root <- goM [] [] value\n")
s = sub1(s, "  putStrLn . (\"heap_hcomp=\" ++) . show =<< readIORef heapCount\n",
    "  putStrLn . (\"heap_hcomp=\" ++) . show =<< readIORef heapCount\n"
    "  putStrLn . (\"heap_nodes=\" ++) . show . sum . map length . I.elems =<< readIORef counts\n")
s += '''
-- (1 if the node is an hcomp, the children countHComp descends into)
hcompKids :: Val -> (Integer,[Val])
hcompKids v = case v of
  VU -> (0,[])
  Ter{} -> (0,[])
  VCon _ us -> (0,us)
  VPCon _ a us _ -> (0,a:us)
  VHComp _ a u vs -> (1,a:u:elems vs)
  VComp _ a u vs -> (0,a:u:elems vs)
  VTrans a _ u -> (0,[a,u])
  VPi a (VLam _ t b) -> (0,[a,t,b])
  VPi a b -> (0,[a,b])
  VPair a b -> (0,[a,b])
  VSigma a b -> (0,[a,b])
  VApp a b -> (0,[a,b])
  VLam _ t b -> (0,[t,b])
  VPLam _ b -> (0,[b])
  VSplit a b -> (0,[a,b])
  VVar{} -> (0,[])
  VOpaque{} -> (0,[])
  VFst a -> (0,[a])
  VSnd a -> (0,[a])
  VPathP a b c -> (0,[a,b,c])
  VAppFormula a _ -> (0,[a])
  VGlue a ts -> (0,a:elems ts)
  VGlueElem a ts -> (0,a:elems ts)
  VUnGlueElem a b ts -> (0,a:b:elems ts)
  VUnGlueElemU a b ts -> (0,a:b:elems ts)
  VHCompU a ts -> (0,a:elems ts)
'''
open("Observe.hs", "w").write(s)
print("observer patched")
