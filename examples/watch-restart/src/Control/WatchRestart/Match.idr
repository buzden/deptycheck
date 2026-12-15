module Control.WatchRestart.Match

import public Control.WatchRestart.Prog

import Data.Fin
import Data.Fuel
import Data.List

import Deriving.Data.Discriminators

import Test.DepTyCheck.Gen

%default total
%language ElabReflection

-----------------------------
--- Behaviour recognition ---
-----------------------------

%runElab deriveDiscriminators `{P}

public export
data Matches : (stdout, stderr : List String) -> List (P True) -> Type where

  StdOutHere : (idx : _) -> InBounds idx ps -> IsStdOut' s cont (index idx ps) ->
               Matches stdout stderr (replaceAt idx cont ps) -> Matches (s::stdout) stderr ps

  StdErrHere : (idx : _) -> InBounds idx ps -> IsStdErr' s cont (index idx ps) ->
               Matches stdout stderr (replaceAt idx cont ps) -> Matches stdout (s::stderr) ps

  SleepHere : (idx : _) -> InBounds idx ps -> IsSleep' _ cont (index idx ps) ->
              Matches stdout stderr (replaceAt idx cont ps) -> Matches stdout stderr ps

  ForkHere : (idx : _) -> InBounds idx ps -> IsFork' l r (index idx ps) ->
             Matches stdout stderr (l::r::deleteAt idx ps) -> Matches stdout stderr ps

  IfRandTrue : (idx : _) -> InBounds idx ps -> IsIfRand' t _ cont (index idx ps) ->
               Matches stdout stderr (replaceAt idx (t `concat` cont) ps) -> Matches stdout stderr ps
  IfRandFalse : (idx : _) -> InBounds idx ps -> IsIfRand' _ e cont (index idx ps) ->
                Matches stdout stderr (replaceAt idx (e `concat` cont) ps) -> Matches stdout stderr ps

  Exits : (idx : _) -> InBounds idx ps -> IsExit (index idx ps) ->
          Matches stdout stderr (deleteAt idx ps) -> Matches stdout stderr ps

  Empty : Matches [] [] []

export
genM : Fuel -> (stdout, stderr : _) -> (p : _) -> Gen MaybeEmpty $ Matches stdout stderr p
