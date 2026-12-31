module UseGen

import Data.List.Lazy
import System.Random.Pure.StdGen
import Test.DepTyCheck.Gen

%default total

-- Each bind adds a choice above the result of the previous bind.
count : Nat -> Gen0 Nat
count Z = pure 0
count (S n) = do
  bit <- frequency [(1, pure 0), (3, pure 1)]
  rest <- count n
  pure $ bit + rest

main : IO ()
main = do
  printLn $ unGenTryN 5 someStdGen $ count 800
  -- The leftmost path fails, but its siblings still contribute.
  let positive = count 4 `suchThat` (> 0)
  printLn $ allDetermValues positive
  printLn $ unGenTryN 10 someStdGen positive
  printLn $ allDetermValues $ positive `suchThat` (> 1)
  printLn $ allDetermValues $ positive `suchThat` (> 3)
  printLn $ allDetermValues $ positive `suchThat` (> 4)
