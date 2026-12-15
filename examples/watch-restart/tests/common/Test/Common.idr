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
testImpl : {default id exitCodesModifier : SortedSet Int -> SortedSet Int} ->
           {default 5 testsCount : Nat} ->
           (cmdWrapper : String -> String) ->
           Gen MaybeEmpty (P True) ->
           {0 check : (so, se : List String) -> P True -> Type} ->
           ((stdout, stderr : List String) -> (p : P True) -> Gen MaybeEmpty $ check stdout stderr p) ->
           IO ()
testImpl cmdWrapper genP genCheck = do
  let ps = unGenTryN testsCount !initStdGen genP
  Lazy.for_ ps $ \p => do
    putStrLn "-----------------------------"
    let exitCodes = exitCodesModifier $ fromList $ map (fromInteger . natToInteger . finToNat) $ Prelude.toList $ exitCodes p

    let progText = interpolate p
    (progFileName, 0) <- mapFst trim <$> System.run "mktemp --tmpdir XXXXXX.sh"
      | _ => putStrLn "ERROR: cannot create a temp file for input"
    Right () <- writeFile progFileName progText
      | Left _ => putStrLn "ERROR: cannot write input"

    let cmd = cmdWrapper "bash \{progFileName}"
    MkRun2Res stdout stderr exitCode <- run2 cmd
    let stdout = lines stdout
    let stderr = lines stderr
    ignore $ removeFile progFileName

    let printBads : IO () = do
      putStrLn "---- command ----"
      putStrLn cmd
      putStrLn "---- program ----"
      putStrLn progText
      putStrLn "---- stdout ----"
      for_ stdout putStrLn
      putStrLn "---- stderr ----"
      for_ stderr putStrLn

    let True = contains exitCode exitCodes
      | False => do
        putStrLn "ERROR: exit code \{show exitCode} is not in allowed exit codes \{show $ Prelude.toList exitCodes}"
        printBads
    putStr "error code ok, "

    let Just _ = head' $ unGenTryN 1 !initStdGen $ genCheck stdout stderr p
      | Nothing => do
        putStrLn "no match"
        printBads
    putStrLn "good match"
