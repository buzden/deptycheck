module Control.WatchRestart

import Data.Fin
import Data.Fuel
import Data.List

import Test.DepTyCheck.Gen

import Text.PrettyPrint.Bernardy

%default total

------------------------
--- Data type itself ---
------------------------

public export
0 ExitCode : Type
ExitCode = Fin 128

public export
data P : (toplevel : Bool) -> Type where
  StdOut : String -> (cont : P tl) -> P tl
  StdErr : String -> (cont : P tl) -> P tl

  Sleep : (sec : Nat) -> (cont : P tl) -> P tl

  Fork   : P True -> (cont : P tl) -> P tl
  IfRand : P False -> P False -> (cont : P tl) -> P tl

  Exit : (n : Maybe ExitCode) -> P tl
  End  : P False

export
genP : Fuel -> (Fuel -> Gen MaybeEmpty String) => (tl : _) -> Gen MaybeEmpty $ P tl

public export
concat : P tl' -> P tl -> P tl
concat (StdOut str x) cont = StdOut str $ concat x cont
concat (StdErr str x) cont = StdErr str $ concat x cont
concat (Sleep sec x) cont = Sleep sec $ concat x cont
concat (Fork x y) cont = Fork x $ concat y cont
concat (IfRand x y z) cont = IfRand x y $ concat z cont
concat (Exit ec) _ = Exit ec
concat End cont = cont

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

-----------------------------
--- Behaviour recognition ---
-----------------------------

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

-----------------------
--- Pretty-printing ---
-----------------------

ifRandThen : Doc opts
ifRandThen = "if [[ $(( RANDOM % 2 )) = 0 ]]; then"

%inline
withCont : {opts : _} -> P tl -> Doc opts -> Doc opts
prettyP : {opts : _} -> P tl -> Doc opts

withCont End x = x
withCont (Exit Nothing) x = x
withCont p x = vappend x $ prettyP p

prettyP $ StdOut str cont = withCont cont $ "echo" <++> pretty str
prettyP $ StdErr str cont = withCont cont $ "echo" <++> pretty str <++> ">&2"
prettyP $ Sleep sec cont = withCont cont $ "sleep" <++> pretty sec
prettyP $ Fork p cont = withCont cont $ do let prettyP = prettyP p
                                           "{" <++> prettyP <++> "} &"
                                             `ifMultiline`
                                             vsep [ "{"
                                                  , indent 2 $ prettyP
                                                  , "} &"
                                                  ]
prettyP $ IfRand t End cont = withCont cont $ do let prettyT = prettyP t
                                                 ifRandThen <++> prettyT <+> ";" <++> "fi"
                                                   `ifMultiline`
                                                   vsep [ ifRandThen
                                                        , indent 2 prettyT
                                                        , "fi"
                                                        ]
prettyP $ IfRand t e cont = withCont cont $ vsep [ ifRandThen
                                                 , indent 2 $ prettyP t
                                                 , "else"
                                                 , indent 2 $ prettyP e
                                                 , "fi"
                                                 ]
prettyP $ Exit (Just n) = "exit" <++> pretty (finToNat n)
prettyP $ Exit Nothing = ""
prettyP End      = ""

export
Pretty (P tl) where
  prettyPrec _ = prettyP

export %hint
InterpolationP : Interpolation (P tl)
InterpolationP = let _ = Opts 152 in ThroughPretty
