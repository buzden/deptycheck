module Control.WatchRestart.Restart.Derive

import public Control.WatchRestart.Restart

import Deriving.DepTyCheck.Gen

%logging "deptycheck.derive.least-effort" 7

Control.WatchRestart.Restart.genR' = deriveGen
