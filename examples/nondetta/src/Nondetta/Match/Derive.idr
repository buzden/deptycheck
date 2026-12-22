module Nondetta.Match.Derive

import Deriving.DepTyCheck.Gen

import public Nondetta.Match

%logging "deptycheck.derive.least-effort" 7

Nondetta.Match.genM = deriveGen
