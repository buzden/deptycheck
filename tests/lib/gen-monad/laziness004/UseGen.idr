module UseGen

import Data.List.Lazy
import Debug.Trace
import System.Random.Pure.StdGen
import Test.DepTyCheck.Gen

%default total

-- Scanning the weights must visit the last alternative once. Drawing
-- from the preceding interval should leave the last alternative alone.
g : Gen0 Nat
g = frequency $
  replicate 20 (1, delay $ pure 0) ++
    [ (1000, delay $ pure 1), (1, delay $ trace "last" $ pure 2) ]

main : IO ()
main = printLn $ unGenTryN 3 someStdGen g
