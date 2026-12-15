module Test

import Deriving.Data.Discriminators

%default total

%language ElabReflection

data MyMaybe : Type -> Type where
  Just : a -> MyMaybe a
  Nothing : MyMaybe a

%runElab deriveDiscriminators `{MyMaybe}

j : (m : MyMaybe a) -> IsJust m => a
j (Just x) @{ItIsJust} = x

n : (m : MyMaybe a) -> IsNothing m => Unit
n Nothing = ()

j' : (m : MyMaybe a) -> IsJust' x m => m = Just x
j' (Just x) @{ItIsJust'} = Refl

n' : (m : MyMaybe a) -> IsNothing' m => m === Nothing
n' Nothing = Refl
