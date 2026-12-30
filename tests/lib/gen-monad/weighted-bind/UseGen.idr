module UseGen

import Data.List.Lazy
import System.Random.Pure.StdGen
import Test.DepTyCheck.Gen

%default total

-- The bind removes a heavy branch and leaves five unequal intervals.
-- Each surviving branch still draws from its own alternatives.
gen : Gen0 (Nat, Nat)
gen = do
  x <- frequency
    [ (1, pure 1), (2, pure 2), (100, pure 0), (3, pure 3)
    , (4, pure 4), (5, pure 5)
    ]
  y <- elements [0, 1, 2]
  guard $ y < x
  pure (x, y)

main : IO ()
main = printLn $ unGenTryN 20 someStdGen gen
