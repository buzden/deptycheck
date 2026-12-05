module Control.WatchRestart

import Data.Fin
import Data.Fin.Set

import Text.PrettyPrint.Bernardy

%default total

------------------------
--- Data type itself ---
------------------------

public export
0 ExitCode : Type
ExitCode = Fin 128

0 ExitCodes : Type
ExitCodes = FinSet ?

public export
data P : Type where
  StdOut : String -> (cont : P) -> P
  StdErr : String -> (cont : P) -> P

  Sleep : (sec : Nat) -> (cont : P) -> P

  Fork   : P -> (cont : P) -> P
  IfRand : P -> P -> (cont : P) -> P

  Exit : (n : ExitCode) -> P
  End  : P

concat : P -> P -> P
concat (StdOut str x) cont = StdOut str $ concat x cont
concat (StdErr str x) cont = StdErr str $ concat x cont
concat (Sleep sec x) cont = Sleep sec $ concat x cont
concat (Fork x y) cont = Fork x $ concat y cont
concat (IfRand x y z) cont = IfRand x y $ concat z cont
concat e@(Exit n) _ = e
concat End cont = cont

isLastEnd : P -> Bool
isLastEnd $ StdOut {cont, _} = isLastEnd cont
isLastEnd $ StdErr {cont, _} = isLastEnd cont
isLastEnd $ Sleep {cont, _}  = isLastEnd cont
isLastEnd $ Fork {cont, _}   = isLastEnd cont
isLastEnd $ IfRand {cont, _} = isLastEnd cont
isLastEnd $ Exit {}          = False
isLastEnd End                = True

possibleExitCodes : (sec : Nat) -> P -> ExitCodes
possibleExitCodes = go True where
  go : (topLevel : Bool) -> (sec : Nat) -> P -> ExitCodes
  go tl sec $ StdOut {cont, _} = go tl sec cont
  go tl sec $ StdErr {cont, _} = go tl sec cont
  go tl sec $ Sleep pause cont = if pause > sec then empty else go tl (sec `minus` pause) cont
  go tl sec $ Fork {cont, _}   = go tl sec cont
  go tl sec $ IfRand t e cont  = (go False sec t `union` go False sec e) `union` go tl sec cont
  go _  sec $ Exit n           = singleton n
  go False sec End             = empty
  go True  sec End             = singleton 0

-----------------------------
--- Behaviour recognition ---
-----------------------------

namespace Event
  public export
  data Event
    = StdOut String
    | StdErr String
    | Exit ExitCode

record ParallelPs where
  constructor Parallel
  parallel : List P

record State where
  constructor Alternatives
  alternatives : List ParallelPs

Semigroup State where
  Alternatives as <+> Alternatives bs = Alternatives $ as <+> bs

Monoid State where
  neutral = Alternatives neutral

empty : State
empty = neutral

prepend : (P -> P) -> State -> State
prepend f st = Alternatives $ st.alternatives <&> \pps => Parallel $ f <$> pps.parallel

bind : (ParallelPs -> State) -> State -> State
bind f st = Alternatives $ st.alternatives >>= alternatives . f

matchesEvent1 : List (Nat, Event) -> P -> (List (Nat, Event), State)

matchesEvent1 [] $ Sleep sec cont = neutral

matchesEvent1 ((t, ev)::tevs) $ Sleep sec cont = if sec > t then neutral else matchesEvent1 ((t `minus` sec, ev)::tevs) cont
matchesEvent1 tevs $ Fork x cont = (tevs, Alternatives $ pure $ Parallel [x, cont])
matchesEvent1 tevs $ IfRand x y cont = (tevs, Alternatives ?matchesEvent1_rhs_7)

matchesEvent1 ((t, StdOut str)::tevs) (StdOut str' cont) = if str == str' then matchesEvent1 tevs cont else neutral
matchesEvent1 ((t, StdErr str)::tevs) (StdErr str' cont) = if str == str' then matchesEvent1 tevs cont else neutral

matchesEvent1 tevs@((_, StdOut _)::_) (StdErr str' cont) = prepend (StdErr str') <$> matchesEvent1 tevs cont
matchesEvent1 tevs@((_, StdErr _)::_) (StdOut str' cont) = prepend (StdOut str') <$> matchesEvent1 tevs cont

matchesEvent1 ((t, Exit x)::tevs) y = ?matchesEvent1_rhs_2

matchesEvent1 tevs y = ?matchesEvent1_rhs_1

matchesEvent : Nat -> Event -> ParallelPs -> State
matchesEvent k x y = ?matchesEvent_rhs

matchesEvents : List (Nat, Event) -> State -> Bool
matchesEvents [] _ = True
matchesEvents _ $ Alternatives [] = False
matchesEvents tevs ps = ?matchesEvents_rhs_1

-----------------------
--- Pretty-printing ---
-----------------------

ifRandThen : Doc opts
ifRandThen = "if [[ $(( RANDOM % 2 )) = 0 ]]; then"

%inline
withCont : {opts : _} -> P -> Doc opts -> Doc opts
prettyP : {opts : _} -> P -> Doc opts

withCont End x = x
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
prettyP $ Exit n = "exit" <++> pretty (finToNat n)
prettyP End      = ""

export
Pretty P where
  prettyPrec _ = prettyP

export %hint
InterpolationP : Interpolation P
InterpolationP = let _ = Opts 152 in ThroughPretty
