module Test

import Control.WatchRestart

import Data.Fuel
import Data.List.Lazy

import System.Random.Pure.StdGen

%default total

main : IO ()
main = do
  let ps = unGenTryN 10 someStdGen $ genP (limit 10) True
  Lazy.for_ ps $ \p => do
    putStrLn "----------------------------------\n"
    putStrLn $ interpolate p
