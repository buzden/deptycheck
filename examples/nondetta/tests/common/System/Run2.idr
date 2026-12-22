module System.Run2

import Data.String

import System
import System.File.ReadWrite

%default total

public export
record Run2Res where
  constructor MkRun2Res
  stdout : String
  stderr : String
  exitCode : Int

export covering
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
