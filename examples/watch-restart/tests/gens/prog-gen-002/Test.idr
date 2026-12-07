module Test

import Control.WatchRestart

import Data.Fuel
import Data.List.Lazy
import Data.SortedSet
import Data.String

import System
import System.File.ReadWrite
import System.Random.Pure.StdGen

%default total

covering
main : IO ()
main = do
  let ps = unGenTryN 10 !initStdGen $ genP (limit 10) True
  Lazy.for_ ps $ \p => do
    putStrLn "-----------------------------"
    let exitCodes = fromList $ map (fromInteger . natToInteger . finToNat) $ Prelude.toList $ exitCodes p
    let progText = interpolate p
    (progFileName, 0) <- mapFst trim <$> System.run "mktemp --tmpdir XXXXXX.sh"
      | _ => putStrLn "ERROR: cannot create a temp file for input"
    Right () <- writeFile progFileName progText
      | Left _ => putStrLn "ERROR: cannot write input"
    exitCode <- system "sh \{progFileName} > /dev/null 2> /dev/null"
    ignore $ removeFile progFileName
    let True = contains exitCode exitCodes
      | False => putStrLn "ERROR: exit code \{show exitCode} is not in allowed exit codes \{show $ Prelude.toList exitCodes}"
    putStrLn "ok"
