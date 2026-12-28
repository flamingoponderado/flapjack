module

public import Flapjack.TypeSound.Op.Common
public import Flapjack.TypeSound.Op.Simple
public import Flapjack.TypeSound.Op.Equality
public import Flapjack.TypeSound.Op.Arithmetic
public import Flapjack.TypeSound.Op.Conversion
public import Flapjack.TypeSound.Op.Alloc
public import Flapjack.TypeSound.Op.Memory
public import Flapjack.TypeSound.Op.StringOps
public import Flapjack.TypeSound.Op.ListOps

@[expose] public section

/-! Source primitive-operator type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Canonical-map witness for `op_type_sound`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_op_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `op_type_sound`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_op_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `op_type_sound`'s extended store typing.
HOL's existential binder `tenvS'` is renamed `tenvSImpl` because the qualifier
witness-name check cannot match a prime-suffixed name; the renaming is
alpha-equivalent. -/
theorem holFmapAsFiniteSupportExistentialWitness_op_type_sound_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).lookup = tenvSImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).finiteSupport =
        tenvSImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl) = tenvSImpl := by
  cases tenvSImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Original `op_type_sound` (`typeSoundScript.sml:698`): applying a typed
non-application primitive operator to a well-typed argument list preserves store
typing and yields a result typed at the operator's result type, or the canonical
exception value `Texn` on a raised exception. HOL's six-conjunct premise is kept
as one hypothesis and its four existentials keep the order `tenvS' store' ffi'
r` (`tenvS'` is alpha-renamed `tenvSImpl`). The unary word-shift, string-length,
vector-length and `configGC` cases are the source's trailing catch-all branch;
the other operators dispatch to per-group case lemmas along HOL's case list.
Proof length: HOL's proof has 361 nonblank lines; the Lean proof and untagged
helper modules in `TypeSound/Op*.lean` total 2456 nonblank lines (about 6.8x),
the excess being the explicit 43-constructor dispatch and per-operator store,
copy and conversion lemmas replacing HOL's rewriting tactics. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "op_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])
  (fmap_as_finite_support_existentials := [tenvSImpl])]
theorem op_type_sound {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value) (op : Op)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (h : goodCtMap ctMap ∧ op ≠ .opapp ∧ typeS ctMap store tenvS ∧
      typeOp op ts t ∧ checkFreevars 0 [] t = true ∧
      List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    ∃ (tenvSImpl : HolFiniteMapExact Nat StoreT), ∃ (store' : Store Value),
      ∃ (ffi' : HolFfiState σ), ∃ (r : Result Value Value),
      storeTypeExtension tenvS tenvSImpl ∧ typeS ctMap store' tenvSImpl ∧
      doApp (store, ffi) op vs.reverse = some ((store', ffi'), r) ∧
      match r with
      | .val v => TypeV 0 ctMap tenvSImpl v t
      | .err (.raise v) => TypeV 0 ctMap tenvSImpl v Texn
      | .err (.abort .typeError) => False
      | .err (.abort .timeoutError) => False
      | .err (.abort (.ffiError _)) => True := by
  obtain ⟨hok, hopne, hts, htop, hfree, hrel⟩ := h
  cases op with
  | arith action ty =>
    exact opTypeSound_arith ctMap tenvS vs ts t store ffi action ty
      hok hts htop hrel
  | fromTo fromTy toTy =>
    exact opTypeSound_fromTo ctMap tenvS vs ts t store ffi fromTy toTy
      hok hts htop hrel
  | shift w shift amount =>
    cases w with
    | w8 =>
      exact opTypeSound_shift8 ctMap tenvS vs ts t store ffi shift amount
        hok hts htop hrel
    | w64 =>
      exact opTypeSound_shift64 ctMap tenvS vs ts t store ffi shift amount
        hok hts htop hrel
  | equality =>
    exact opTypeSound_equality ctMap tenvS vs ts t store ffi hok hts htop hrel
  | test test ty =>
    exact opTypeSound_test ctMap tenvS vs ts t store ffi test ty
      hok hts htop hrel
  | opapp => exact (hopne rfl).elim
  | opassign =>
    exact opTypeSound_opassign ctMap tenvS vs ts t store ffi hok hts htop hrel
  | opref =>
    exact opTypeSound_opref ctMap tenvS vs ts t store ffi hok hts htop hrel
  | opderef =>
    exact opTypeSound_opderef ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aw8alloc =>
    exact opTypeSound_aw8alloc ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aw8sub =>
    exact opTypeSound_aw8sub ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aw8length =>
    exact opTypeSound_aw8length ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aw8update =>
    exact opTypeSound_aw8update ctMap tenvS vs ts t store ffi hok hts htop hrel
  | copyStrStr =>
    exact opTypeSound_copyStrStr ctMap tenvS vs ts t store ffi hok hts htop hrel
  | copyStrAw8 =>
    exact opTypeSound_copyStrAw8 ctMap tenvS vs ts t store ffi hok hts htop hrel
  | copyAw8Str =>
    exact opTypeSound_copyAw8Str ctMap tenvS vs ts t store ffi hok hts htop hrel
  | copyAw8Aw8 =>
    exact opTypeSound_copyAw8Aw8 ctMap tenvS vs ts t store ffi hok hts htop hrel
  | xorAw8StrUnsafe => simp [typeOp] at htop
  | implode =>
    exact opTypeSound_implode ctMap tenvS vs ts t store ffi hok hts htop hrel
  | explode =>
    exact opTypeSound_explode ctMap tenvS vs ts t store ffi hok hts htop hrel
  | strsub =>
    exact opTypeSound_strsub ctMap tenvS vs ts t store ffi hok hts htop hrel
  | strlen =>
    exact opTypeSound_strlen ctMap tenvS vs ts t store ffi hok hts htop hrel
  | strcat =>
    exact opTypeSound_strcat ctMap tenvS vs ts t store ffi hok hts htop hrel
  | vfromList =>
    exact opTypeSound_vfromList ctMap tenvS vs ts t store ffi hok hts htop hrel
  | vsub =>
    exact opTypeSound_vsub ctMap tenvS vs ts t store ffi hok hts htop hrel
  | vlength =>
    exact opTypeSound_vlength ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aalloc =>
    exact opTypeSound_aalloc ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aallocEmpty =>
    exact opTypeSound_aallocEmpty ctMap tenvS vs ts t store ffi
      hok hts htop hfree hrel
  | aallocFixed => simp [typeOp] at htop
  | asub =>
    exact opTypeSound_asub ctMap tenvS vs ts t store ffi hok hts htop hrel
  | alength =>
    exact opTypeSound_alength ctMap tenvS vs ts t store ffi hok hts htop hrel
  | aupdate =>
    exact opTypeSound_aupdate ctMap tenvS vs ts t store ffi hok hts htop hrel
  | vsubUnsafe => simp [typeOp] at htop
  | asubUnsafe => simp [typeOp] at htop
  | aupdateUnsafe => simp [typeOp] at htop
  | aw8subUnsafe => simp [typeOp] at htop
  | aw8updateUnsafe => simp [typeOp] at htop
  | thunkOp th => simp [typeOp] at htop
  | listAppend =>
    exact opTypeSound_listAppend ctMap tenvS vs ts t store ffi
      hok hts htop hrel
  | configGC =>
    exact opTypeSound_configGC ctMap tenvS vs ts t store ffi hok hts htop hrel
  | ffi name =>
    exact opTypeSound_ffi ctMap tenvS vs ts t store ffi name
      hok hts htop hrel
  | eval => simp [typeOp] at htop
  | envId => simp [typeOp] at htop

end Flapjack.TypeSound
