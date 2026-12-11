module Test

import Control.WatchRestart

import Data.Fuel

import Test.Common

%default total

genF, matchF : Fuel
genF = limit 4
matchF = limit 20

covering
main : IO ()
main = testImpl id (genP genF True) (\stdout, stderr, p => genM matchF stdout stderr [p])
