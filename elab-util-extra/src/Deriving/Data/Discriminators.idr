module Deriving.Data.Discriminators

import public Language.Reflection.Compat -- public due to compiler's bug #2439
import public Language.Reflection.Expr -- public due to compiler's bug #2439

----------------
--- Defaults ---
----------------

||| By the given name returns a name of disciminator type and discriminator constructor.
|||
||| For simple discriminator for name `A` it gives `IsA` for type and `ItIsA` for constructor.
||| For non-simple one it does `IsA'` and `ItIsA'` respectively.
|||
||| `::` is translated as if it is named `Cons`, `:<` as if `Snoc`.
|||
||| Please notice that namespaces of the given name are dropped.
||| Non-UN-Basic names are converted to strings.
public export
defaultNaming : (simpleDiscriminator : Bool) -> Name -> Maybe (Name, Name)
defaultNaming simple name = Just $ do
  let nameStr = show $ dropNS name
  let nameStr = case nameStr of
                  "::" => "Cons"
                  ":<" => "Snoc"
                  x => x
  let nameStr = if simple then nameStr else nameStr ++ "'"
  mapHom (UN . Basic) ("Is" ++ nameStr, "ItIs" ++ nameStr)

-----------------------
--- Mode derivators ---
-----------------------

hiddenConArgs : Con -> List Arg
hiddenConArgs con = con.args <&> { piInfo := ImplicitArg, count := M0 }

deriveSimple : Visibility -> TypeInfo -> Con -> (tyName, conName : Name) -> Elab ()
deriveSimple vis ti con tyName conName = declare $ pure $
  IData EmptyFC (specified vis) Nothing $ do
    let tiArgs = flip appArg implicitTrue <$> ti.args
    MkData EmptyFC tyName (Just $ MkArg MW ExplicitArg Nothing (reAppAny (var ti.name) tiArgs) .-> type) [] $ pure $
      MkTy EmptyFC (MkFCVal EmptyFC conName) $
        piAll (var tyName .$ reAppAny (var con.name) (autoAppArg <$> con.args)) $ hiddenConArgs con

deriveNonSimple : Visibility -> TypeInfo -> Con -> (tyName, conName : Name) -> Elab ()
deriveNonSimple vis ti con tyName conName = declare $ pure $
  IData EmptyFC (specified vis) Nothing $
    MkData EmptyFC tyName (Just $ piAll (MkArg MW ExplicitArg Nothing con.type .-> type) con.args) [] $ pure $
      MkTy EmptyFC (MkFCVal EmptyFC conName) $ do
        let conArgs = autoAppArg <$> con.args
        let conApp = reAppAny (var con.name) conArgs
        piAll (reAppAny (var tyName) conArgs .$ conApp) $ hiddenConArgs con

-------------
--- Modes ---
-------------

public export
data SimplicityMode = SimpleOnly | NonSimpleOnly | Both

shouldDeriveSimple : SimplicityMode -> Bool
shouldDeriveSimple SimpleOnly    = True
shouldDeriveSimple NonSimpleOnly = False
shouldDeriveSimple Both          = True

shouldDeriveNonSimple : SimplicityMode -> Bool
shouldDeriveNonSimple SimpleOnly    = False
shouldDeriveNonSimple NonSimpleOnly = True
shouldDeriveNonSimple Both          = True

----------------------------
--- User-facing function ---
----------------------------

||| Derives discmiminator types for the given type, something like `IsJust` for `Maybe`.
|||
||| This function can derive two types of discriminators: simple and non-simple.
||| Simple one takes a value and just says that the value is of a particular constructor.
||| Non-simple one has constructor's arguments in its aruments too.
|||
||| For example, for constructor `Just` simple discriminator would be
||| ```idris
||| data IsJust : Maybe _ -> Type where
|||   ItIsJust : IsJust (Just _)
||| ```
|||
||| Non-simple discriminator would be
||| ```idris
||| data IsJust' : a -> Maybe a -> Type where
|||   ItIsJust' : IsJust' x (Just x)
||| ```
|||
||| Please notice that in the case of GADT non-simple constructor can be defined on a subset of a type.
||| Say, for `::` constructor of type `Vect` type `IsCons` would be of type `a -> Vect n a -> Vect (S n) a -> Type`.
|||
||| Usege example: %runElab deriveDiscriminators `{X}
||| This function derives a discriminator for each constructor of the given type, unless it's prohibited by the `naming` argument.
||| You also can change whether to derive only simple, only non-simple or both types of discriminators with the `mode` argument.
|||
||| You can customize using naming with the `naming` function.
||| Please notice that namespaces of names given by the `naming` will be dropped.
export
deriveDiscriminators : {default Public visibility : _} ->
                       {default defaultNaming naming : _} ->
                       {default Both mode : SimplicityMode} ->
                       (type : Name) -> Elab ()
deriveDiscriminators ty = do
  ti <- getInfo' ty
  for_ ti.cons $ \con => do
    when (shouldDeriveSimple mode) $
      whenJust (naming True con.name) $ \(tyName, conName) =>
        deriveSimple visibility ti con tyName conName
    when (shouldDeriveNonSimple mode) $
      whenJust (naming False con.name) $ \(tyName, conName) =>
        deriveNonSimple visibility ti con tyName conName
