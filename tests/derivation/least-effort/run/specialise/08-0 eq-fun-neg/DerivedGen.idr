module DerivedGen

import RunDerivedGen

import Deriving.DepTyCheck.Gen

%default total

data T : Type where
  MkT : (name : Nat) -> (name = Prelude.minus) -> T

Show T where
  show (MkT _ _) impossible

checkedGen : Fuel -> Gen MaybeEmpty T
checkedGen = deriveGen

main : IO Unit
main = runGs [ G (\f => checkedGen f) ]

