module Control.WatchRestart

import Data.Fin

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

concat : P tl -> P tl -> P tl
concat (StdOut str x) cont = StdOut str $ concat x cont
concat (StdErr str x) cont = StdErr str $ concat x cont
concat (Sleep sec x) cont = Sleep sec $ concat x cont
concat (Fork x y) cont = Fork x $ concat y cont
concat (IfRand x y z) cont = IfRand x y $ concat z cont
concat e@(Exit _) _ = e
concat End cont = cont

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
  parallel : List $ P True

record State where
  constructor Alternatives
  alternatives : List ParallelPs

Semigroup State where
  Alternatives as <+> Alternatives bs = Alternatives $ as <+> bs

Monoid State where
  neutral = Alternatives neutral

empty : State
empty = neutral

prepend : (P True -> P True) -> State -> State
prepend f st = Alternatives $ st.alternatives <&> \pps => Parallel $ f <$> pps.parallel

bind : (ParallelPs -> State) -> State -> State
bind f st = Alternatives $ st.alternatives >>= alternatives . f

matchesEvent1 : List (Nat, Event) -> P True -> Maybe (List (Nat, Event), State)

matchesEvent1 [] $ Sleep sec cont = matchesEvent1 [] cont
matchesEvent1 ((t, ev)::tevs) $ Sleep sec cont = if sec > t then empty else matchesEvent1 ((t `minus` sec, ev)::tevs) cont

matchesEvent1 tevs $ Fork x cont = Just (tevs, Alternatives $ pure $ Parallel [x, cont])
matchesEvent1 tevs $ IfRand x y cont = Just (tevs, Alternatives ?matchesEvent1_rhs_7)

matchesEvent1 ((t, StdOut str)::tevs) (StdOut str' cont) = if str == str' then matchesEvent1 tevs cont else empty
matchesEvent1 ((t, StdErr str)::tevs) (StdErr str' cont) = if str == str' then matchesEvent1 tevs cont else empty
matchesEvent1 tevs@((_, StdOut _)::_) (StdErr str' cont) = map (prepend $ StdErr str') <$> matchesEvent1 tevs cont
matchesEvent1 tevs@((_, StdErr _)::_) (StdOut str' cont) = map (prepend $ StdOut str') <$> matchesEvent1 tevs cont
matchesEvent1 [] (StdOut {}) = empty
matchesEvent1 [] (StdErr {}) = empty
matchesEvent1 ((_, Exit {})::tevs) (StdOut {}) = empty
matchesEvent1 ((_, Exit {})::tevs) (StdErr {}) = empty

matchesEvent1 ((t, Exit 0)::tevs) (Exit Nothing) = Just neutral
matchesEvent1 ((t, Exit x)::tevs) (Exit (Just n)) = if x == n then Just neutral else empty
matchesEvent1 _ (Exit {}) = Nothing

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
