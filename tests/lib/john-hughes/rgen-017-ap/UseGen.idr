module UseGen

import Data.List.Lazy

import Test.DepTyCheck.Gen

import System.Random.Pure.StdGen

%default total

%cg chez lazy=weakMemo

subg : Gen0 Int
subg = do
  a <- elements [0 .. 1000]
  guard $ a `mod` 20 == 0
  pure a

gen : Gen0 (Int, Int)
gen = do
  [| ( subg, elements [0 .. 1000000] ) |]

main : IO Unit
main = Lazy.traverse_ printLn $ unGenTryN 10 someStdGen gen
