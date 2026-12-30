module UseGen

import Data.List.Lazy

import Test.DepTyCheck.Gen

import System.Random.Pure.StdGen

%default total

%cg chez lazy=weakMemo

fromInt : Int -> Nat1
fromInt x with (cast {to=Integer} x)
  _ | x' with (decSo $ x' >= 1)
    _ | Yes prf = fromInteger x'
    _ | No _    = one

els : List Int -> Gen0 Int
els xs = frequency $ fromFoldable xs <&> \x => (fromInt $ x `mod` 19, delay $ pure x)

gen : Gen0 (Int, Int)
gen = do
  (a, k) <- [| ( els [the Int 0 .. 1000], els [0 .. 100000] ) |]
  guard $ a `mod` 20 == 0
  pure (a, k)

main : IO Unit
main = Lazy.traverse_ printLn $ unGenTryN 10 someStdGen gen
