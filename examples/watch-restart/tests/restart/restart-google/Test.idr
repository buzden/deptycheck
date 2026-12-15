module Test

import Control.WatchRestart

import Data.Fuel
import Data.SortedSet

import Test.Common

import System.Random.Pure.StdGen

%default total

genF, matchF : Fuel
genF = limit 4
restartF = limit 20

covering
main : IO ()
main = do
  timeout <- pick1 $ choose (1, 7)
  lookedRepeats <- pick1 $ choose (1, 5)
  testImpl
    {exitCodesModifier = insert 137} -- for our timeout
    ("timeout --signal=9 \{show $ timeout * lookedRepeats + 2} ./wa-re-google \{show timeout} " ++)
    (genP genF True)
    (\stdout, stderr, p => genR restartF lookedRepeats timeout stdout stderr [p])
