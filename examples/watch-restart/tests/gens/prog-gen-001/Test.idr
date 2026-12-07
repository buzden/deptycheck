module Test

import Control.WatchRestart.Prog.Derive

import Data.Fuel
import Data.List.Lazy

import Test.DepTyCheck.Gen

import System.Random.Pure.StdGen

%default total

%hint
someStrings : Gen MaybeEmpty String
someStrings = forgetStructure $ pack <$> listOf {length=choose (1, 10)} (choose ('a', 'z'))

main : IO ()
main = do
  let ps = unGenTryN 10 someStdGen $ genP (limit 10) True
  Lazy.for_ ps $ \p => do
    putStrLn "----------------------------------\n"
    putStrLn $ interpolate p
