module Nondetta

import public Nondetta.Match.Derive
import public Nondetta.Prog.Derive

import public Test.DepTyCheck.Gen

export %hint
SomeStrings : Gen MaybeEmpty String
SomeStrings = forgetStructure $ pack <$> listOf {length=choose (1, 10)} (choose ('a', 'z'))
