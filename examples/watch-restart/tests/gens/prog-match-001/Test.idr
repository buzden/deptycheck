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

record Run2Res where
  constructor MkRun2Res
  stdout : String
  stderr : String
  exitCode : Int

covering
run2 : HasIO io => (cmd : String) -> io Run2Res
run2 cmd = do
  (errFileName, 0) <- mapFst trim <$> System.run "mktemp --tmpdir XXXXXX.stderr"
    | (_, errCode) => pure $ MkRun2Res "" "" errCode
  (stdout, exitCode) <- run "{ \{cmd}\n} 2> \{errFileName}"
  Right stderr <- readFile errFileName
    | Left fe => do
      ignore $ removeFile errFileName
      pure $ MkRun2Res stdout "" exitCode
  ignore $ removeFile errFileName
  pure $ MkRun2Res stdout stderr exitCode

genF, matchF : Fuel
genF = limit 4
matchF = limit 20

covering
main : IO ()
main = do
  let ps = unGenTryN 5 !initStdGen $ genP genF True
  Lazy.for_ ps $ \p => do
    putStrLn "-----------------------------"
    let exitCodes = fromList $ map (fromInteger . natToInteger . finToNat) $ Prelude.toList $ exitCodes p

    let progText = interpolate p
    (progFileName, 0) <- mapFst trim <$> System.run "mktemp --tmpdir XXXXXX.sh"
      | _ => putStrLn "ERROR: cannot create a temp file for input"
    Right () <- writeFile progFileName progText
      | Left _ => putStrLn "ERROR: cannot write input"

    MkRun2Res stdout stderr exitCode <- run2 "bash \{progFileName}"
    let stdout = lines stdout
    let stderr = lines stderr
    ignore $ removeFile progFileName

    let True = contains exitCode exitCodes
      | False => putStrLn "ERROR: exit code \{show exitCode} is not in allowed exit codes \{show $ Prelude.toList exitCodes}"
    putStr "error code ok, "

    let Just _ = head' $ unGenTryN 1 !initStdGen $ genM matchF stdout stderr [p]
      | Nothing => do
        putStrLn "no match"
        putStrLn "---- program ----"
        putStrLn progText
        putStrLn "---- stdout ----"
        for_ stdout putStrLn
        putStrLn "---- stderr ----"
        for_ stderr putStrLn
    putStrLn "good match"
