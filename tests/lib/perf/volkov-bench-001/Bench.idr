module Bench

import Control.Monad.Random

import Data.Fuel
import Data.List
import Data.String

import System
import System.Clock
import System.File
import System.Random.Pure.StdGen

import Test.DepTyCheck.Gen

%default covering

data Level = L | M1 | M2 | H

data Atom = Atm Nat Level

--------------------------------------------------------------------------------
--          Generators
--------------------------------------------------------------------------------

level : Gen NonEmpty Level
level = elements [L, M1, M2, H]

number : Gen NonEmpty Nat
number = elements [0, 1, 2, 3, 4]

applicative : Nat -> Gen MaybeEmpty (List Atom)
applicative 0     = pure []
applicative (S n) = [| [| Atm (relax number) (relax level) |] :: applicative n |]

bindsMaybeEmpty : Nat -> Gen MaybeEmpty (List Atom)
bindsMaybeEmpty 0     = pure []
bindsMaybeEmpty (S n) = do
  l  <- relax level
  v  <- relax number
  as <- bindsMaybeEmpty n
  pure $ Atm v l :: as

bindsNonEmpty : Nat -> Gen NonEmpty (List Atom)
bindsNonEmpty 0     = pure []
bindsNonEmpty (S n) = do
  l  <- level
  v  <- number
  as <- bindsNonEmpty n
  pure $ Atm v l :: as

bindsForgetful : Nat -> Gen MaybeEmpty (List Atom)
bindsForgetful 0     = pure []
bindsForgetful (S n) = do
  a  <- forgetStructure atom
  as <- bindsForgetful n
  pure $ a :: as
  where
    atom : Gen MaybeEmpty Atom
    atom = do
      l <- relax level
      v <- relax number
      pure $ Atm v l

--------------------------------------------------------------------------------
--          Timing
--------------------------------------------------------------------------------

now : IO Double
now = do
  t <- clockTime Monotonic
  pure $ cast (seconds t) + cast (nanoseconds t) * 1.0e-9

-- A checksum of a list, for the values to be surely computed
weigh : List Atom -> Nat
weigh = foldl (\acc, (Atm n l) => acc + n + code l) 0
  where
    code : Level -> Nat
    code L  = 0
    code M1 = 1
    code M2 = 2
    code H  = 3

||| Runs a generator the given number of times starting with a fixed seed,
||| returns microseconds per run and the sum of the checksums.
time : (runs : Nat) -> Gen MaybeEmpty (List Atom) -> IO (Double, Nat)
time runs gen = do
  t0 <- now
  let go : Nat -> StdGen -> Nat -> Nat
      go 0     _    acc = acc
      go (S k) seed acc = case runRandom seed $ unGen' gen of
        (seed, Nothing) => go k seed acc
        (seed, Just xs) => go k seed (acc + weigh xs)
  sum <- pure $ go runs (mkStdGen 42) 0
  t1 <- now
  pure ((t1 - t0) * 1.0e6 / cast runs, sum)

generators : List (String, Nat -> Gen MaybeEmpty (List Atom))
generators =
  [ ("applicative"       , applicative)
  , ("binds, MaybeEmpty" , bindsMaybeEmpty)
  , ("binds, NonEmpty"   , relax . bindsNonEmpty)
  , ("binds, forgetful"  , bindsForgetful)
  ]

column : String -> String
column = padLeft 20 ' '

main : IO ()
main = do
  args <- getArgs
  let runs : Nat := case args of
        [_, n] => fromMaybe 200 $ parsePositive n
        _      => 200
  putStrLn "Microseconds to generate a list, mean of \{show runs} runs\n"
  ignore $ fPutStrLn stderr $ padLeft 6 ' ' "length" ++ concatMap (column . fst) generators
  for_ (the (List Nat) [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]) $ \len => do
    ignore $ fPutStr stderr $ padLeft 6 ' ' $ show len
    for_ generators $ \(_, gen) => do
      (us, _) <- time runs $ gen len
      ignore $ fPutStr stderr $ column $ show $ the Integer $ cast us
    ignore $ fPutStrLn stderr ""
