module Control.WatchRestart.Prog

import Data.Fin
import Data.Fuel
import Data.SortedSet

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
exitCodes : P tl -> SortedSet ExitCode
exitCodes $ StdOut str cont = exitCodes cont
exitCodes $ StdErr str cont = exitCodes cont
exitCodes $ Sleep sec cont  = exitCodes cont
exitCodes $ Fork x cont     = exitCodes cont
exitCodes $ IfRand x y cont = (exitCodes x `union` exitCodes y) `union` exitCodes cont
exitCodes $ Exit Nothing    = singleton 0
exitCodes $ Exit (Just x)   = singleton x
exitCodes End               = empty

-----------------------
--- Pretty-printing ---
-----------------------

ifRandThen : {opts : _} -> {default True dir : Bool} -> Doc opts
ifRandThen = "if" <++> (if dir then "" else "! ") <+> "[[ $(( RANDOM % 2 )) = 0 ]]; then"

%inline
withCont : {opts : _} -> P tl -> Doc opts -> Doc opts
prettyP : {opts : _} -> P tl -> Doc opts

withCont End x = x
withCont (Exit Nothing) x = x
withCont p x = vappend x $ prettyP p

prettyP $ StdOut str cont = withCont cont $ "echo" <++> pretty str
prettyP $ StdErr str cont = withCont cont $ "echo" <++> pretty str <++> ">&2"
prettyP $ Sleep sec cont = withCont cont $ "sleep" <++> pretty sec
prettyP $ Fork p cont = withCont cont $ vsep [ "{"
                                             , indent 2 $ prettyP p
                                             , "} &"
                                             ]
prettyP $ IfRand End End cont = withCont cont $ vsep [ ifRandThen
                                                     , indent 2 "true"
                                                     , "fi"
                                                     ]
prettyP $ IfRand t End cont = withCont cont $ vsep [ ifRandThen
                                                   , indent 2 $ prettyP t
                                                   , "fi"
                                                   ]
prettyP $ IfRand End e cont = withCont cont $ vsep [ ifRandThen {dir=False}
                                                   , indent 2 "true"
                                                   , "else"
                                                   , indent 2 $ prettyP e
                                                   , "fi"
                                                   ]
prettyP $ IfRand t e cont = withCont cont $ vsep [ ifRandThen
                                                 , indent 2 $ prettyP t
                                                 , "else"
                                                 , indent 2 $ prettyP e
                                                 , "fi"
                                                 ]
prettyP $ Exit (Just n) = "exit" <++> pretty (finToNat n)
prettyP $ Exit Nothing = "exit 0"
prettyP End = ""

export
Pretty (P tl) where
  prettyPrec _ = prettyP

export %hint
InterpolationP : Interpolation (P tl)
InterpolationP = let _ = Opts 152 in ThroughPretty
