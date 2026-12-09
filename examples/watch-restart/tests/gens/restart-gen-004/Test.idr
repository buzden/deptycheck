module Test

import Control.WatchRestart.Restart.Derive

import Data.Fuel
import Data.List.Lazy

import Test.DepTyCheck.Gen

import System.Random.Pure.StdGen

%default total

main : IO ()
main = printLn $ not $ null $ unGenTryN 10 someStdGen $ genR (limit 10) 3 5
  [ "a", "a", "a" ] [ "c", "c", "c" ]
    [ StdOut "a" $ StdErr "c" $ Sleep 6 $ StdOut "b" $ Exit Nothing
    ]
