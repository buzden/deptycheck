module Control.WatchRestart.Restart

import public Control.WatchRestart.Match
import public Control.WatchRestart.Prog

import Data.Fin
import Data.Fin.Minus
import Data.List

import Deriving.DepTyCheck.Gen

%default total

-----------------------------
--- Behaviour recognition ---
-----------------------------

public export
data MatchesR : (secOrig, secCurr : Nat) -> (stdout, stderr : List String) -> List (P True) -> Type where

  StdOutHere : (idx : _) -> InBounds idx ps -> (discr : IsStdOut (index idx ps) s cont) -> (time : Fin $ S secCurr) ->
               MatchesR secOrig (secCurr - time) stdout stderr (replaceAt idx cont ps) -> MatchesR secOrig secCurr (s::stdout) stderr ps

  StdErrHere : (idx : _) -> InBounds idx ps -> (discr : IsStdErr (index idx ps) s cont) -> (time : Fin $ S secCurr) ->
               MatchesR secOrig (secCurr - time) stdout stderr (replaceAt idx cont ps) -> MatchesR secOrig secCurr stdout (s::stderr) ps

  SleepHere : (idx : _) -> InBounds idx ps -> (discr : IsSleep (index idx ps) t cont) -> IsJust (natToFin t $ S secCurr) => (time : Fin _) ->
              MatchesR secOrig (secCurr - fromJust (natToFin t _) - time) stdout stderr (replaceAt idx cont ps) ->
              MatchesR secOrig secCurr stdout stderr ps

  ForkHere : (idx : _) -> InBounds idx ps -> (discr : IsFork (index idx ps) l r) -> (time : Fin $ S secCurr) ->
             MatchesR secOrig secCurr stdout stderr (l::r::deleteAt idx ps) -> MatchesR secOrig secCurr stdout stderr ps

  IfRandTrue : (idx : _) -> InBounds idx ps -> (discr : IsIfRand (index idx ps) t _ cont) -> (time : Fin $ S secCurr) ->
               MatchesR secOrig (secCurr - time) stdout stderr (replaceAt idx (t `concat` cont) ps) -> MatchesR secOrig secCurr stdout stderr ps
  IfRandFalse : (idx : _) -> InBounds idx ps -> (discr : IsIfRand (index idx ps) _ e cont) -> (time : Fin $ S secCurr) ->
                MatchesR secOrig (secCurr - time) stdout stderr (replaceAt idx (e `concat` cont) ps) -> MatchesR secOrig secCurr stdout stderr ps

  Exits : (idx : _) -> InBounds idx ps -> IsExit (index idx ps) _ ->
          MatchesR secOrig secCurr stdout stderr (deleteAt idx ps) -> MatchesR secOrig secCurr stdout stderr ps

  Empty : MatchesR _ _ [] [] []

  RestartTimeout : MatchesR secOrig secOrig stdout stderr ps -> MatchesR secOrig Z stdout stderr ps

public export
GenOrderTuning "Restart.StdOutHere".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

public export
GenOrderTuning "Restart.StdErrHere".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

public export
GenOrderTuning "Restart.SleepHere".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

public export
GenOrderTuning "Restart.ForkHere".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

public export
GenOrderTuning "Restart.IfRandTrue".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

public export
GenOrderTuning "Restart.IfRandFalse".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

export
genR : Fuel -> (secOrig, secCurr : _) -> (stdout, stderr : _) -> (p : _) -> Gen MaybeEmpty $ MatchesR secOrig secCurr stdout stderr p
