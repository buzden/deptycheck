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
data P : (possibleExitCodes : ExitCodes) -> Type where
  StdOut : String -> (cont : P pec) -> P pec
  StdErr : String -> (cont : P pec) -> P pec

  Sleep : (sec : Nat) -> (cont : P pec) -> P pec

  Fork   : P pec' -> (cont : P pec) -> P pec
  IfRand : P pecT -> P pecE -> (cont : P pec) -> P ((pecT `union` pecE) `union` pec)

  Exit : (n : ExitCode) -> P $ singleton n
  End  : P Set.empty

isLastEnd : P pec -> Bool
isLastEnd $ StdOut {cont, _} = isLastEnd cont
isLastEnd $ StdErr {cont, _} = isLastEnd cont
isLastEnd $ Sleep {cont, _}  = isLastEnd cont
isLastEnd $ Fork {cont, _}   = isLastEnd cont
isLastEnd $ IfRand {cont, _} = isLastEnd cont
isLastEnd $ Exit {}          = False
isLastEnd End                = True

possibleExitCodes : (sec : Nat) -> P pec -> ExitCodes
possibleExitCodes = go True where
  go : forall pec. (topLevel : Bool) -> (sec : Nat) -> P pec -> ExitCodes
  go tl sec $ StdOut {cont, _} = go tl sec cont
  go tl sec $ StdErr {cont, _} = go tl sec cont
  go tl sec $ Sleep pause cont = if pause > sec then empty else go tl (sec `minus` pause) cont
  go tl sec $ Fork {cont, _}   = go tl sec cont
  go tl sec $ IfRand t e cont  = (go False sec t `union` go False sec e) `union` go tl sec cont
  go _  sec $ Exit n           = singleton n
  go False sec End             = empty
  go True  sec End             = singleton 0

-----------------------
--- Pretty-printing ---
-----------------------

ifRandThen : Doc opts
ifRandThen = "if [[ $(( RANDOM % 2 )) = 0 ]]; then"

%inline
withCont : {opts : _} -> P pec -> Doc opts -> Doc opts
prettyP : {opts : _} -> P pec -> Doc opts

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
Pretty (P pec) where
  prettyPrec _ = prettyP

export %hint
InterpolationP : Interpolation (P pec)
InterpolationP = let _ = Opts 152 in ThroughPretty
