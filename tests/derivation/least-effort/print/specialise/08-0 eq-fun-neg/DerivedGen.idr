module DerivedGen

import Deriving.DepTyCheck.Gen

%language ElabReflection

%default total

data T : Type where
  MkT : (name : Nat) -> (name = Prelude.minus) -> T

%runElab deriveGenPrinter @{MainCoreDerivator @{LeastEffort}} $ Fuel -> Gen MaybeEmpty T
