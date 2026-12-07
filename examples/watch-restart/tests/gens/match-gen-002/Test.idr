module Test

import Control.WatchRestart.Match.Derive

import Data.Fuel
import Data.List.Lazy

import Test.DepTyCheck.Gen

import System.Random.Pure.StdGen

%default total

main : IO ()
main = printLn $ not $ null $ unGenTryN 10 someStdGen $ genM (limit 10)
  [ "a", "b" ] [ "c" ]
    [ StdOut "a" $ StdErr "c" $ Exit Nothing
    , StdOut "b" $ Exit $ Just 3
    ]
