module Test

import Control.WatchRestart.Match.Derive

import Data.Fuel
import Data.List.Lazy

import Test.DepTyCheck.Gen

import System.Random.Pure.StdGen

%default total

main : IO ()
main = printLn $ not $ null $ unGenTryN 10 someStdGen $ genM (limit 20)
  [ "xz" ] [ "vt", "no" ]
    [ Fork
      ( Fork
        ( Fork (Sleep 0 $ Exit $ Just 64)
        $ Sleep 2
        $ Exit $ Just 113
        )
      $ StdErr "no"
      $ Exit $ Just 35
      )
    $ IfRand (StdOut "xz" $ Fork (Exit $ Just 54) $ End) (StdErr "tgcb" End)
    $ StdErr "vt"
    $ Exit $ Just $ 54
    ]
