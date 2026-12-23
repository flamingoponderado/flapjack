module

public import Flapjack.Misc.SetCoe
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.SemanticsHOL.Typed
public import Flapjack.FiniteMap.ComposeExact
public import Flapjack.FiniteMap.RangeExact

@[expose] public section

/-! Source-state type invariants: the counterpart of `state_invariant_def` from
`cakeml/semantics/proofs/semanticsPropsScript.sml`. -/
namespace Flapjack.SemanticsProps
open Flapjack Flapjack.SemanticsHOL Flapjack.TypeSoundInvariants Flapjack.TypeSystemHOL
  Flapjack.SemanticPrimitivesHOL Flapjack.Basis.Pure.MlString Flapjack.HolFiniteMapExact

/-- Exact HOL `state_invariant_def` (`semanticsPropsScript.sml:165`): a source
state is invariant when some constructor map and store-typing map make it
type-sound and the range of the constructors' type-identifier component lies
inside the state's type identifiers. HOL's `(SND ∘ SND) o_f ctMap` keeps the
`num` field of each constructor entry, and `∅` is the empty type-identifier
set. -/
@[hol "cakeml/semantics/proofs/semanticsPropsScript.sml" "state_invariant_def"
  (fmap_as_finite_support_existentials := [ctors, store])]
noncomputable def stateInvariant {σ : Type} (st : SourceState σ) : Prop :=
  ∃ (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)),
    ∃ (store : HolFiniteMapExact Nat StoreT),
      (range (composeFun (fun entry => entry.2.2) ctors) : Set Nat) ⊆
        (st.typeIds : Set Nat) ∧
        typeSoundInvariant st.semSt st.semEnv ctors store (∅ : Set Nat) st.tenv

/-- Canonical-map witness for the `state_invariant_def` constructor-map witness. -/
theorem holFmapAsFiniteSupportExistentialWitness_stateInvariant_ctors
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctors)).lookup = ctors.lookup ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctors)).finiteSupport =
      ctors.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctors) = ctors := by
  cases ctors
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map witness for the `state_invariant_def` store-typing witness. -/
theorem holFmapAsFiniteSupportExistentialWitness_stateInvariant_store
    (store : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).lookup = store.lookup ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).finiteSupport =
      store.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store) = store := by
  cases store
  exact ⟨rfl, rfl, rfl⟩

end Flapjack.SemanticsProps
