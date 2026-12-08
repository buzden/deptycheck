module Control.WatchRestart.Restart.Derive

import public Control.WatchRestart.Restart

import Deriving.DepTyCheck.Gen

%logging "deptycheck" 7

Control.WatchRestart.Restart.genR = deriveGen
