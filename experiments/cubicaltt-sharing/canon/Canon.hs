{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}
-- Alpha-canonical interning of values and memo tables keyed on it.
--
-- Every interned value carries a summary (h, ns): ns lists its free dimension
-- names in order of first occurrence, and h hashes the value with each free
-- name replaced by its position in ns and each bound name by its binder
-- distance.  Two values with equal (h, ns) are equal up to renaming of bound
-- dimension names (up to a 128-bit hash collision).  The summary of a node is
-- computed from the summaries of its children, so interning costs one step
-- per new heap node.  A Kan operation or a substitution is keyed by the
-- summary of its redex, written as a pseudo-node over interned arguments.
module Canon
  ( Summ(..), Item(..), internS, intern, sysItems, formItems, memoV, envItems
  , canonReport, noteCapture, hashStr, summOf, classCount, itemNames, envNames
  ) where

import CTT
import Connections
import Control.Exception (evaluate)
import Control.Monad (when, forM_)
import Data.Bits
import Data.Char (ord)
import Data.IORef
import Data.List (foldl', elemIndex)
import Data.Word
import qualified Data.IntMap.Strict as I
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Data.Array.IO (IOArray, newArray)
import Data.Array.Base (unsafeRead, unsafeWrite)
import System.IO.Unsafe
import System.IO (hPutStrLn, stderr)
import System.Mem.StableName

data Summ = Summ { sK :: !Int, sH1 :: !Int, sH2 :: !Int, sNs :: [Name] }

-- A redex or node, flattened: child summaries, free name occurrences,
-- literals, and binders with their scope.
data Item = IV !Summ | IN !Name | II !Int | IB !Name [Item]

itemNames :: [Item] -> [Name]
itemNames its = reverse (go [] [] its)
  where
    go _ acc [] = acc
    go bound acc (x:xs) = case x of
      IV s    -> go bound (foldl' (add bound) acc (sNs s)) xs
      IN n    -> go bound (add bound acc n) xs
      II _    -> go bound acc xs
      IB b ys -> go bound (go (b:bound) acc ys) xs
    add bound acc n | n `elem` bound || n `elem` acc = acc
                    | otherwise = n : acc

itemStream :: [Name] -> [Item] -> [Int]
itemStream ns its = go [] its []
  where
    go _ [] k = k
    go bound (x:xs) k = case x of
      IV s    -> 1 : sH1 s : sH2 s : length (sNs s)
                   : foldr (\n r -> pos bound n : r) (go bound xs k) (sNs s)
      IN n    -> 2 : pos bound n : go bound xs k
      II i    -> 3 : i : go bound xs k
      IB b ys -> 4 : go (b:bound) ys (5 : go bound xs k)
    pos bound n = case elemIndex n bound of
      Just k  -> -1 - k
      Nothing -> case elemIndex n ns of
        Just k  -> k
        Nothing -> error "Canon: name outside its own support"

mixA, mixB :: Int -> Int -> Int
mixA h x = let y = (h `xor` x) * fromIntegral (0xff51afd7ed558ccd :: Word64)
           in y `xor` (y `shiftR` 32)
mixB h x = let y = (rotate h 23 + x) * fromIntegral (0xc4ceb9fe1a85ec53 :: Word64)
           in y `xor` (y `shiftR` 29)

mkSumm :: Int -> [Item] -> Summ
mkSumm tag its =
  let ns = itemNames its
      st = tag : itemStream ns its
      !h1 = foldl' mixA (fromIntegral (0x9E3779B97F4A7C15 :: Word64)) st
      !h2 = foldl' mixB (fromIntegral (0xC2B2AE3D27D4EB4F :: Word64)) st
      !k = foldl' (\h n -> mixB h (nameInt n)) h1 ns
  in Summ k h1 h2 ns

nameInt :: Name -> Int
nameInt (Gen n) = n
nameInt (Name x) = hashStr x

hashStr :: String -> Int
hashStr = foldl' (\h c -> mixA h (ord c)) 7

--------------------------------------------------------------------------------
-- Tables

type Tbl = IORef (I.IntMap [(Int,[Name],Val)])

{-# NOINLINE classes #-}
classes :: Tbl
classes = unsafePerformIO (newIORef I.empty)
{-# NOINLINE memos #-}
memos :: Tbl
memos = unsafePerformIO (newIORef I.empty)

lookupTbl :: Tbl -> Summ -> IO (Maybe Val)
lookupTbl t (Summ k _ h2 ns) = do
  m <- readIORef t
  pure $ case I.lookup k m of
    Nothing -> Nothing
    Just es -> case [ v | (h,n,v) <- es, h == h2, n == ns ] of
      (v:_) -> Just v
      []    -> Nothing

insertTbl :: Tbl -> Summ -> Val -> IO ()
insertTbl t (Summ k _ h2 ns) v = modifyIORef' t (I.insertWith (++) k [(h2,ns,v)])

-- Representatives, by heap identity.
{-# NOINLINE reps #-}
reps :: IORef (I.IntMap [(StableName Val, Summ)])
reps = unsafePerformIO (newIORef I.empty)

lookupRep :: StableName Val -> IO (Maybe Summ)
lookupRep sn = do
  m <- readIORef reps
  pure (I.lookup (hashStableName sn) m >>= lookup sn)

insertRep :: StableName Val -> Summ -> IO ()
insertRep sn s = modifyIORef' reps (I.insertWith (++) (hashStableName sn) [(sn,s)])

-- A bounded forwarding cache from raw nodes to their representative.
data Fwd = NoFwd | Fwd !(StableName Val) Val !Summ
fwdBits :: Int
fwdBits = 20
{-# NOINLINE fwds #-}
fwds :: IOArray Int Fwd
fwds = unsafePerformIO (newArray (0, (1 `shiftL` fwdBits) - 1) NoFwd)

-- Counters: tag -> (hits, misses); tag 0 counts class merges and new classes.
{-# NOINLINE counters #-}
counters :: IORef (I.IntMap (Int,Int))
counters = unsafePerformIO (newIORef I.empty)
bump :: Int -> Bool -> IO ()
bump tag hit = do
  modifyIORef' counters (I.insertWith add tag (if hit then (1,0) else (0,1)))
  n <- readIORef ticks
  writeIORef ticks $! n + 1
  when (n .&. (2^(19::Int) - 1) == 0 && n > 0) $ do
    cs <- readIORef counters
    hPutStrLn stderr ("canon-progress " ++ show (I.toList cs))
    sh <- readIORef shapes
    hPutStrLn stderr ("canon-shapes " ++ show [ (t, IS.size x) | (t,x) <- I.toList sh ])
  where add (a,b) (c,d) = let !x = a+c; !y = b+d in (x,y)

-- Distinct redexes per tag when free names are ignored as well: what a memo
-- keyed up to renaming of free names would have to compute.
{-# NOINLINE shapes #-}
shapes :: IORef (I.IntMap IS.IntSet)
shapes = unsafePerformIO (newIORef I.empty)
noteShape :: Int -> Summ -> IO ()
noteShape tag s = modifyIORef' shapes (I.insertWith IS.union tag (IS.singleton (sH1 s `xor` sH2 s)))

{-# NOINLINE ticks #-}
ticks :: IORef Int
ticks = unsafePerformIO (newIORef 0)

{-# NOINLINE captures #-}
captures :: IORef Int
captures = unsafePerformIO (newIORef 0)
{-# NOINLINE noteCapture #-}
noteCapture :: a -> a
noteCapture x = unsafeDupablePerformIO (modifyIORef' captures (+1) >> pure x)

classCount :: IO Int
classCount = (sum . map length . I.elems) <$> readIORef classes

canonReport :: IO ()
canonReport = do
  cs <- readIORef counters
  let name t = maybe ("tag" ++ show t) id (lookup t
        [(0,"intern"),(101,"act"),(102,"actRename"),(103,"swap"),(104,"hcomp")
        ,(105,"comp"),(106,"trans"),(107,"normal"),(108,"eval"),(109,"hfill"),(110,"fill")
        ,(111,"transFill"),(112,"extend"),(113,"appSplit")])
  forM_ (I.toList cs) $ \(t,(h,m)) ->
    putStrLn ("canon " ++ name t ++ " hits=" ++ show h ++ " misses=" ++ show m)
  n <- classCount
  putStrLn ("canon classes=" ++ show n)
  ms <- (sum . map length . I.elems) <$> readIORef memos
  putStrLn ("canon memo_entries=" ++ show ms)
  sh <- readIORef shapes
  forM_ (I.toList sh) $ \(t,x) -> putStrLn ("canon " ++ name t ++ " shapes=" ++ show (IS.size x))
  c <- readIORef captures
  putStrLn ("canon binder_captures=" ++ show c)

--------------------------------------------------------------------------------
-- Terms: a structural identity and the variables a closure can read.

data Free = All | Uses !(S.Set Ident) !(S.Set Name)

funion :: Free -> Free -> Free
funion (Uses xs ds) (Uses ys es) = Uses (S.union xs ys) (S.union ds es)
funion _ _ = All
funions :: [Free] -> Free
funions = foldl' funion (Uses S.empty S.empty)
withoutX :: Ident -> Free -> Free
withoutX x (Uses xs ds) = Uses (S.delete x xs) ds
withoutX _ All = All
withoutD :: Name -> Free -> Free
withoutD d (Uses xs ds) = Uses xs (S.delete d ds)
withoutD _ All = All
dims :: [Name] -> Free
dims ds = Uses S.empty (S.fromList ds)
needsX :: Ident -> Free -> Bool
needsX x (Uses xs _) = S.member x xs
needsX _ All = True
needsD :: Name -> Free -> Bool
needsD i (Uses _ ds) = S.member i ds
needsD _ All = True

freeTer :: Ter -> Free
freeTer t = case t of
  Var x -> Uses (S.singleton x) S.empty
  U -> none
  Lam x a b -> funion (freeTer a) (withoutX x (freeTer b))
  PLam i b -> withoutD i (freeTer b)
  Pi a -> freeTer a
  Sigma a -> freeTer a
  App a b -> two a b
  Pair a b -> two a b
  Fst a -> freeTer a
  Snd a -> freeTer a
  Con _ ts -> funions (map freeTer ts)
  PCon _ a ts ps -> funion (funions (map freeTer (a:ts))) (dims (concatMap supportFormula ps))
  AppFormula a p -> funion (freeTer a) (dims (supportFormula p))
  PathP a b c -> funions (map freeTer [a,b,c])
  HComp a b s -> box a b s
  HFill a b s -> box a b s
  Comp a b s -> box a b s
  Fill a b s -> box a b s
  Trans a p b -> funion (two a b) (dims (supportFormula p))
  Glue a s -> funion (freeTer a) (sysFree s)
  GlueElem a s -> funion (freeTer a) (sysFree s)
  UnGlueElem a b s -> box a b s
  Where b ds -> case ds of
    MutualDecls _ decls ->
      foldr withoutX (funions (freeTer b : concat [ [freeTer a, freeTer d] | (_,(a,d)) <- decls ]))
                     (declIdents decls)
    _ -> freeTer b
  Split _ _ ty brs -> funions (freeTer ty : map br brs)
  Sum _ _ _ ls -> funions (map lab ls)
  HSum _ _ _ ls -> funions (map lab ls)
  Undef _ a -> freeTer a
  Hole _ -> All
 where none = Uses S.empty S.empty
       two a b = funion (freeTer a) (freeTer b)
       box a b s = funion (two a b) (sysFree s)
       sysFree (Sys ws) = funions [ funion (dims (M.keys f)) (freeTer u) | (f,u) <- ws ]
       br (OBranch _ xs e) = foldr withoutX (freeTer e) xs
       br (PBranch _ xs is e) = foldr withoutD (foldr withoutX (freeTer e) xs) is
       lab (OLabel _ tele) = teleF tele none
       lab (PLabel _ tele is sys) = teleF tele (foldr withoutD (sysFree sys) is)
       teleF [] k = k
       teleF ((x,a):r) k = funion (freeTer a) (withoutX x (teleF r k))

{-# NOINLINE terInfos #-}
terInfos :: IORef (I.IntMap [(StableName Ter,(Int,Free))])
terInfos = unsafePerformIO (newIORef I.empty)

{-# NOINLINE terInfo #-}
terInfo :: Ter -> (Int,Free)
terInfo t0 = unsafeDupablePerformIO $ do
  t <- evaluate t0
  sn <- makeStableName t
  m <- readIORef terInfos
  let h = hashStableName sn
  case I.lookup h m >>= lookup sn of
    Just r -> pure r
    Nothing -> do
      let !k = hashStr (show t)
          !f = freeTer t
          r = (k,f)
      modifyIORef' terInfos (I.insertWith (++) h [(sn,r)])
      pure r

{-# NOINLINE ctxIds #-}
ctxIds :: IORef (I.IntMap [(StableName Ctxt,Int)], Int)
ctxIds = unsafePerformIO (newIORef (I.empty,0))

{-# NOINLINE ctxId #-}
ctxId :: Ctxt -> Int
ctxId c0 = unsafeDupablePerformIO $ do
  c <- evaluate c0
  sn <- makeStableName c
  (m,n) <- readIORef ctxIds
  let h = hashStableName sn
  case I.lookup h m >>= lookup sn of
    Just r -> pure r
    Nothing -> do
      writeIORef ctxIds (I.insertWith (++) h [(sn,n)] m, n+1)
      pure n

--------------------------------------------------------------------------------
-- Interning

formItems :: Formula -> [Item]
formItems phi = case phi of
  Dir Zero  -> [II 10]
  Dir One   -> [II 11]
  Atom i    -> [II 12, IN i]
  NegAtom i -> [II 13, IN i]
  a :/\: b  -> II 14 : formItems a ++ formItems b
  a :\/: b  -> II 15 : formItems a ++ formItems b

faceItems :: Face -> [Item]
faceItems f = II (M.size f) : concat [ [IN n, II (if d == Zero then 0 else 1)] | (n,d) <- M.toAscList f ]

sysItems :: System Val -> (System Val, [Item])
sysItems (Sys ws) =
  let rs = [ (f, internS w) | (f,w) <- ws ]
  in ( Sys [ (f,w') | (f,(w',_)) <- rs ]
     , II (length ws) : concat [ faceItems f ++ [IV s] | (f,(_,s)) <- rs ] )

-- The part of an environment a term can read, as key items, and the
-- environment with those values interned.  With whole = True every binding
-- is kept: closures that survive into a normal form (sums, splits, holes)
-- are printed with their whole environment.
envItems :: Bool -> Ter -> Env -> (Int, Env, [Item])
envItems whole t (Env (ctx,vs,fs,no@(Nameless os))) =
  let (k,w0) = terInfo t
      (vs',its) = walk (if whole then All else w0) ctx vs fs
  in (k, Env (ctx,vs',fs,no), II (hashStr (show (S.toAscList os))) : its)
 where
  walk w c us ps = case (c,us,ps) of
    (Upd x r, v:vr, _)
      | needsX x w -> let (v',s) = internS v
                          (vr',its) = walk (withoutX x w) r vr ps
                      in (v':vr', II 31 : II (hashStr x) : IV s : its)
      | otherwise  -> let (vr',its) = walk w r vr ps in (v:vr', its)
    (Sub i r, _, p:pr)
      | needsD i w -> let (us',its) = walk (withoutD i w) r us pr
                      in (us', II 32 : II (hashStr (show i)) : formItems p ++ its)
      | otherwise  -> walk w r us pr
    (Def loc _ r, _, _)
      | null us && null ps -> (us, [II 33, II (ctxId c)])
      | otherwise -> let (us',its) = walk All r us ps
                     in (us', II 35 : II (hashStr (show loc)) : its)
    _ -> (us, [II 34])

-- The dimension names a term can see through its environment.
envNames :: Ter -> Env -> [Name]
envNames t rho = let (_,_,its) = envItems False t rho in itemNames its

closureWhole :: Ter -> Bool
closureWhole t = case t of
  Lam{}  -> False
  PLam{} -> False
  _      -> True

rebuild :: Val -> (Val, Summ)
rebuild v = case v of
  VU -> (v, mkSumm 1 [])
  Ter t e -> let (k,e',its) = envItems (closureWhole t) t e in (Ter t e', mkSumm 2 (II k : its))
  VPi a b -> n2 3 VPi a b
  VSigma a b -> n2 4 VSigma a b
  VPair a b -> n2 5 VPair a b
  VCon c vs -> let rs = map internS vs
               in (VCon c (map fst rs), mkSumm 6 (II (hashStr c) : II (length vs) : map (IV . snd) rs))
  VPCon c a vs phis ->
    let (a',sa) = internS a
        rs = map internS vs
    in (VPCon c a' (map fst rs) phis,
        mkSumm 7 (II (hashStr c) : IV sa : II (length vs) : map (IV . snd) rs
                  ++ II (length phis) : concatMap formItems phis))
  VPathP a b c -> let (a',sa) = internS a; (b',sb) = internS b; (c',sc) = internS c
                  in (VPathP a' b' c', mkSumm 8 [IV sa, IV sb, IV sc])
  VPLam i b -> let (b',sb) = internS b in (VPLam i b', mkSumm 9 [IB i [IV sb]])
  VGlue a ts -> let (a',sa) = internS a; (ts',its) = sysItems ts
                in (VGlue a' ts', mkSumm 10 (IV sa : its))
  VGlueElem a ts -> let (a',sa) = internS a; (ts',its) = sysItems ts
                    in (VGlueElem a' ts', mkSumm 11 (IV sa : its))
  VUnGlueElem u a ts -> let (u',su) = internS u; (a',sa) = internS a; (ts',its) = sysItems ts
                        in (VUnGlueElem u' a' ts', mkSumm 12 (IV su : IV sa : its))
  VHCompU a ts -> let (a',sa) = internS a; (ts',its) = sysItems ts
                  in (VHCompU a' ts', mkSumm 13 (IV sa : its))
  VComp i a u ts -> let (a',sa) = internS a; (u',su) = internS u; (ts',its) = sysItems ts
                    in (VComp i a' u' ts', mkSumm 14 [IV su, IB i (IV sa : its)])
  VHComp i a u ts -> let (a',sa) = internS a; (u',su) = internS u; (ts',its) = sysItems ts
                     in (VHComp i a' u' ts', mkSumm 15 [IV sa, IV su, IB i its])
  VTrans a phi u -> let (a',sa) = internS a; (u',su) = internS u
                    in (VTrans a' phi u', mkSumm 16 (IV sa : IV su : formItems phi))
  VVar x t -> let (t',st) = internS t in (VVar x t', mkSumm 17 [II (hashStr x), IV st])
  VOpaque x t -> let (t',st) = internS t in (VOpaque x t', mkSumm 18 [II (hashStr x), IV st])
  VFst a -> let (a',sa) = internS a in (VFst a', mkSumm 19 [IV sa])
  VSnd a -> let (a',sa) = internS a in (VSnd a', mkSumm 20 [IV sa])
  VSplit a b -> n2 21 VSplit a b
  VApp a b -> n2 22 VApp a b
  VAppFormula a phi -> let (a',sa) = internS a in (VAppFormula a' phi, mkSumm 23 (IV sa : formItems phi))
  VLam x a b -> let (a',sa) = internS a; (b',sb) = internS b
                in (VLam x a' b', mkSumm 24 [II (hashStr x), IV sa, IV sb])
  VUnGlueElemU u a ts -> let (u',su) = internS u; (a',sa) = internS a; (ts',its) = sysItems ts
                         in (VUnGlueElemU u' a' ts', mkSumm 25 (IV su : IV sa : its))
 where n2 tag con a b = let (a',sa) = internS a; (b',sb) = internS b
                        in (con a' b', mkSumm tag [IV sa, IV sb])

-- The representative of a value's alpha-class, with its summary.  Forces the
-- value completely.
{-# NOINLINE internS #-}
internS :: Val -> (Val, Summ)
internS v0 = unsafeDupablePerformIO $ do
  v <- evaluate v0
  sn <- makeStableName v
  known <- lookupRep sn
  case known of
    Just s -> pure (v,s)
    Nothing -> do
      let slot = hashStableName sn .&. ((1 `shiftL` fwdBits) - 1)
      f <- unsafeRead fwds slot
      case f of
        Fwd sn' r s | sn' == sn -> pure (r,s)
        _ -> do
          let (v1,s) = rebuild v
          _ <- evaluate (sH1 s)
          found <- lookupTbl classes s
          case found of
            Just r -> do
              bump 0 True
              unsafeWrite fwds slot (Fwd sn r s)
              pure (r,s)
            Nothing -> do
              bump 0 False
              noteShape 0 s
              r <- evaluate v1
              sn1 <- makeStableName r
              insertRep sn1 s
              insertTbl classes s r
              unsafeWrite fwds slot (Fwd sn r s)
              pure (r,s)

intern :: Val -> Val
intern = fst . internS

summOf :: Val -> Summ
summOf = snd . internS

-- The value of a redex, computed once per alpha-class of the redex.
{-# NOINLINE memoV #-}
memoV :: Int -> [Item] -> Val -> Val
memoV tag its compute = unsafeDupablePerformIO $ do
  let s = mkSumm tag its
  _ <- evaluate (sH1 s)
  found <- lookupTbl memos s
  case found of
    Just v -> bump tag True >> pure v
    Nothing -> do
      bump tag False
      noteShape tag s
      v <- evaluate (intern compute)
      insertTbl memos s v
      pure v
