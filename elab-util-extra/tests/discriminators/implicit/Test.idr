module Test

import Deriving.Data.Discriminators

%default total

%language ElabReflection

data X : Fin n -> List a -> Type where
  Here  : X FZ (x::xs)
  There : X n xs -> X (FS n) (x::xs)

%runElab deriveDiscriminators `{X}

h : (x : X f l) -> IsHere x => Unit
h Here = ()

t : (x : X f l) -> IsThere x => Unit
t (There x) = ()

t' : (x : X (FS f) (y::ys)) -> IsThere' x' x => Unit
t' (There x) = ()
