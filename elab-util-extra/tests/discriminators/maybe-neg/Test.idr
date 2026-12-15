module Test

import Deriving.Data.Discriminators

%default total

%language ElabReflection

%runElab deriveDiscriminators `{Just}
