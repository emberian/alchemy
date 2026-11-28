#!/usr/bin/env python3
"""The smaller variant: upstream's evaluator untouched, and a readback that
interns the normal form (normalNF, in normal_nf.hs.frag).  Run in a tree that already has Canon.hs and
the observer."""
def sub1(s, old, new):
    assert s.count(old) == 1, (s.count(old), old)
    return s.replace(old, new)

normal_nf = open("normal_nf.hs.frag").read()

c = open("Connections.hs").read()
c = sub1(c, "fresh :: Nominal a => a -> Name\n",
    "{-# NOINLINE nfFlag #-}\n"
    "nfFlag :: IORef Bool\n"
    "nfFlag = unsafePerformIO (newIORef False)\n"
    "setNF :: Bool -> IO ()\n"
    "setNF = writeIORef nfFlag\n"
    "{-# NOINLINE nfOn #-}\n"
    "nfOn :: a -> Bool\n"
    "nfOn _ = unsafeDupablePerformIO (readIORef nfFlag)\n"
    "\n"
    "fresh :: Nominal a => a -> Name\n")
open("Connections.hs", "w").write(c)

src = open("Eval.hs").read()
src = sub1(src, "import Connections\nimport CTT\n", "import Connections\nimport CTT\nimport Canon\n")
start = src.index("instance Normal Val where\n  normal ns v = case v of\n")
end = src.index("instance Normal (Nameless a) where")
body = src[start + len("instance Normal Val where\n"):end]
body = "\n".join(l[2:] if l.startswith("  ") else l for l in body.split("\n"))
body = sub1(body, "normal ns v = case v of\n", "normalRaw :: [String] -> Val -> Val\nnormalRaw ns v = case v of\n")
src = (src[:start] +
       "instance Normal Val where\n"
       "  normal ns v | nfOn v = normalNF ns [] 0 v\n"
       "              | otherwise = normalRaw ns v\n\n" + normal_nf + body + src[end:])
open("Eval.hs", "w").write(src)

m = open("Main.hs").read()
m = sub1(m, "import Observe (observe)\n", "import Observe (observe)\nimport Canon (canonReport)\nimport Connections (setNF)\n")
m = sub1(m, "                let e = mod $ E.eval (TC.env tenv) body\n",
    "                canon <- liftIO $ lookupEnv \"CUBICAL_CANON\"\n"
    "                liftIO $ setNF (canon == Just \"nf\")\n"
    "                let e = mod $ E.eval (TC.env tenv) body\n")
m = sub1(m, "                stop <- liftIO getCurrentTime\n",
    "                liftIO $ when (canon /= Nothing) canonReport\n"
    "                liftIO $ setNF False\n"
    "                stop <- liftIO getCurrentTime\n")
open("Main.hs", "w").write(m)
print("patched (nf only)")
