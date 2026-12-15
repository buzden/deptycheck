module Test

import Deriving.Data.Discriminators

%default total

%language ElabReflection

%runElab deriveDiscriminators `{Vect}

co : (v : Vect n a) -> IsCons v => a
co (x::xs) @{ItIsCons} = x

ni : (v : Vect n a) -> IsNil v => Unit
ni [] = ()

co' : (v : Vect (S n) a) -> IsCons' x xs v => v = x::xs
co' (x::xs) @{ItIsCons'} = Refl
