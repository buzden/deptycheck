module Test.Common

import public Test.DepTyCheck.Gen

import public Control.WatchRestart.Prog

import Data.List.Lazy
import Data.SortedSet
import Data.String

import System
import System.File.ReadWrite
import System.Random.Pure.StdGen
import System.Run2

export covering
testImpl : (cmdWrapper : String -> String) ->
           Gen MaybeEmpty (P True) ->
           {0 check : (so, se : List String) -> P True -> Type} ->
           ((stdout, stderr : List String) -> (p : P True) -> Gen MaybeEmpty $ check stdout stderr p) ->
           IO ()
testImpl cmdWrapper genP genCheck = do
  let ps = unGenTryN 5 !initStdGen genP
  Lazy.for_ ps $ \p => do
    putStrLn "-----------------------------"
    let exitCodes = fromList $ map (fromInteger . natToInteger . finToNat) $ Prelude.toList $ exitCodes p

    let progText = interpolate p
    (progFileName, 0) <- mapFst trim <$> System.run "mktemp --tmpdir XXXXXX.sh"
      | _ => putStrLn "ERROR: cannot create a temp file for input"
    Right () <- writeFile progFileName progText
      | Left _ => putStrLn "ERROR: cannot write input"

    MkRun2Res stdout stderr exitCode <- run2 $ cmdWrapper "bash \{progFileName}"
    let stdout = lines stdout
    let stderr = lines stderr
    ignore $ removeFile progFileName

    let True = contains exitCode exitCodes
      | False => putStrLn "ERROR: exit code \{show exitCode} is not in allowed exit codes \{show $ Prelude.toList exitCodes}"
    putStr "error code ok, "

    let Just _ = head' $ unGenTryN 1 !initStdGen $ genCheck stdout stderr p
      | Nothing => do
        putStrLn "no match"
        putStrLn "---- program ----"
        putStrLn progText
        putStrLn "---- stdout ----"
        for_ stdout putStrLn
        putStrLn "---- stderr ----"
        for_ stderr putStrLn
    putStrLn "good match"
