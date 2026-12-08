module Control.WatchRestart.Match.Derive

import public Control.WatchRestart.Match

import Deriving.DepTyCheck.Gen

%logging "deptycheck" 7

Control.WatchRestart.Match.genM = deriveGen
