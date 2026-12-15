module Control.WatchRestart

import public Control.WatchRestart.Match.Derive
import public Control.WatchRestart.Prog.Derive
import public Control.WatchRestart.Restart.Derive

import public Test.DepTyCheck.Gen

export %hint
SomeStrings : Gen MaybeEmpty String
SomeStrings = forgetStructure $ pack <$> listOf {length=choose (1, 10)} (choose ('a', 'z'))
