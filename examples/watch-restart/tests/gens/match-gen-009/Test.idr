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
        ( Fork (Sleep 0 $ Exit Nothing)
        $ Exit Nothing
        )
      $ StdErr "no"
      $ Exit Nothing
      )
    $ IfRand (StdOut "xz" $ Fork (Exit Nothing) $ End) End
    $ StdErr "vt"
    $ Exit Nothing
    ]
