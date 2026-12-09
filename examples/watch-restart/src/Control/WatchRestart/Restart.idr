module Control.WatchRestart.Restart

import public Control.WatchRestart.Match
import public Control.WatchRestart.Prog

import public Data.Fin
import public Data.Fin.Minus
import public Data.List

import Deriving.DepTyCheck.Gen

%default total

-----------------------------
--- Behaviour recognition ---
-----------------------------

public export
data MatchesR : (controlledRestarts : Nat) -> (secOrig, secCurr : Nat) -> (stdout, stderr : List String) -> (pOrig, pCurr : List $ P True) -> Type where

  StdOutHere : (idx : _) -> InBounds idx ps -> (discr : IsStdOut (index idx ps) s cont) ->
               MatchesR cr secOrig secCurr stdout stderr po (replaceAt idx cont ps) -> MatchesR cr secOrig secCurr (s::stdout) stderr po ps

  StdErrHere : (idx : _) -> InBounds idx ps -> (discr : IsStdErr (index idx ps) s cont) ->
               MatchesR cr secOrig secCurr stdout stderr po (replaceAt idx cont ps) -> MatchesR cr secOrig secCurr stdout (s::stderr) po ps

  SleepHere : (idx : _) -> InBounds idx ps -> (discr : IsSleep (index idx ps) t cont) -> IsJust (natToFin t $ S secCurr) =>
              MatchesR cr secOrig (secCurr - fromJust (natToFin t _)) stdout stderr po (replaceAt idx cont ps) ->
              MatchesR cr secOrig secCurr stdout stderr po ps
  SleepTimeout : (idx : _) -> InBounds idx ps -> (discr : IsSleep (index idx ps) t cont) -> Nothing = (natToFin t $ S secCurr) =>
                 MatchesR cr secOrig secOrig stdout stderr po po ->
                 MatchesR (S cr) secOrig secCurr stdout stderr po ps
  RestartTimeout : MatchesR cr secOrig secOrig stdout stderr po po -> MatchesR (S cr) secOrig Z stdout stderr po _

  UncontrolledRestarts : MatchesR Z _ _ _ _ _ _

  ForkHere : (idx : _) -> InBounds idx ps -> (discr : IsFork (index idx ps) l r) ->
             MatchesR cr secOrig secCurr stdout stderr po (l::r::deleteAt idx ps) -> MatchesR cr secOrig secCurr stdout stderr po ps

  IfRandTrue : (idx : _) -> InBounds idx ps -> (discr : IsIfRand (index idx ps) t _ cont) ->
               MatchesR cr secOrig secCurr stdout stderr po (replaceAt idx (t `concat` cont) ps) -> MatchesR cr secOrig secCurr stdout stderr po ps
  IfRandFalse : (idx : _) -> InBounds idx ps -> (discr : IsIfRand (index idx ps) _ e cont) ->
                MatchesR cr secOrig secCurr stdout stderr po (replaceAt idx (e `concat` cont) ps) -> MatchesR cr secOrig secCurr stdout stderr po ps

  Exits : (idx : _) -> InBounds idx ps -> (discr : IsExit (index idx ps) _) ->
          MatchesR cr secOrig secCurr stdout stderr po (deleteAt idx ps) -> MatchesR cr secOrig secCurr stdout stderr po ps

  Empty : MatchesR _ _ _ [] [] _ []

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
GenOrderTuning "Restart.SleepTimeout".dataCon where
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

public export
GenOrderTuning "Restart.Exits".dataCon where
  isConstructor = itIsConstructor
  deriveFirst _ _ = [`{discr}]

export
genR' : Fuel -> (cr : _) -> (secOrig, secCurr : _) -> (stdout, stderr : _) -> (pOrig, pCurr : _) ->
                Gen MaybeEmpty $ MatchesR cr secOrig secCurr stdout stderr pOrig pCurr

export
genR : Fuel -> (cr : _) -> (sec : _) -> (stdout, stderr : _) -> (p : _) -> Gen MaybeEmpty $ MatchesR cr sec sec stdout stderr p p
genR fl _ _ _ _ _ = genR' fl _ _ _ _ _ _ _
