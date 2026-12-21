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
    {exitCodesModifier = insert 137 . insert 124} -- for our timeout
    -- Notice that all forks are stopped as soon as the main thread exits. This may be not the best behaviour.
    ("timeout -k 1 \{show $ timeout * lookedRepeats + 2} unshare --user --map-root-user --pid --fork --kill-child ./wa-re-google \{show timeout} " ++)
    (genP genF True)
    (\stdout, stderr, p => genR restartF lookedRepeats timeout stdout stderr $ p ::: [])
