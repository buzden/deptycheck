module Control.WatchRestart.Match

import public Control.WatchRestart.Prog

import Data.Fin
import Data.Fuel
import Data.List

import Test.DepTyCheck.Gen

%default total

-----------------------------
--- Behaviour recognition ---
-----------------------------

public export
data IsStdOut : P tl -> String -> P tl -> Type where
  ItIsStdOut : IsStdOut (StdOut s cont) s cont

public export
data IsStdErr : P tl -> String -> P tl -> Type where
  ItIsStdErr : IsStdErr (StdErr s cont) s cont

public export
data IsSleep : P tl -> Nat -> P tl -> Type where
  ItIsSleep : IsSleep (Sleep t cont) t cont

public export
data IsIfRand : P tl -> (t, e : P False) -> P tl -> Type where
  ItIsIfRand : IsIfRand (IfRand t e cont) t e cont

public export
data IsFork : P tl -> P True -> P tl -> Type where
  ItIsFork : IsFork (Fork x cont) x cont

public export
data IsExit : P tl -> Maybe ExitCode -> Type where
  ItIsExit : IsExit (Exit ec) ec

public export
data Matches : (stdout, stderr : List String) -> List (P True) -> Type where

  StdOutHere : (idx : _) -> InBounds idx ps -> IsStdOut (index idx ps) s cont ->
               Matches stdout stderr (replaceAt idx cont ps) -> Matches (s::stdout) stderr ps

  StdErrHere : (idx : _) -> InBounds idx ps -> IsStdErr (index idx ps) s cont ->
               Matches stdout stderr (replaceAt idx cont ps) -> Matches stdout (s::stderr) ps

  SleepHere : (idx : _) -> InBounds idx ps -> IsSleep (index idx ps) _ cont ->
              Matches stdout stderr (replaceAt idx cont ps) -> Matches stdout (s::stderr) ps

  ForkHere : (idx : _) -> InBounds idx ps -> IsFork (index idx ps) l r ->
             Matches stdout stderr (l::r::deleteAt idx ps) -> Matches stdout stderr ps

  IfRandTrue : (idx : _) -> InBounds idx ps -> IsIfRand (index idx ps) t _ cont ->
               Matches stdout stderr (replaceAt idx (t `concat` cont) ps) -> Matches stdout stderr ps
  IfRandFalse : (idx : _) -> InBounds idx ps -> IsIfRand (index idx ps) t e cont ->
                Matches stdout stderr (replaceAt idx (e `concat` cont) ps) -> Matches stdout stderr ps

  Exits : (idx : _) -> InBounds idx ps -> IsExit (index idx ps) _ ->
          Matches stdout stderr (deleteAt idx ps) -> Matches stdout stderr ps

  Empty : Matches [] [] []

export
genM : Fuel -> (stdout, stderr : _) -> (p : _) -> Gen MaybeEmpty $ Matches stdout stderr p
