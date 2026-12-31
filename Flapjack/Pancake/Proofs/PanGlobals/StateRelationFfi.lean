module

public import Flapjack.Pancake.Proofs.PanGlobals.StateRelationExact

@[expose] public section

namespace Flapjack.PanGlobalsStateRelationFfi

open Flapjack

/-- HOL `s with ffi := x` for the dependent FFI-host field of the exact state
    carrier: the same state with a replacement FFI state of another host type. -/
def panStateWithFfi {width : Nat} [NeZero width] {β γ : Type}
    (state : PanSemStateFiniteExact width β) (ffi : HolFfiState γ) :
    PanSemStateFiniteExact width γ where
  locals := state.locals
  globals := state.globals
  structs := state.structs
  code := state.code
  eshapes := state.eshapes
  memory := state.memory
  memaddrs := state.memaddrs
  shMemaddrs := state.shMemaddrs
  clock := state.clock
  be := state.be
  ffi := ffi
  baseAddr := state.baseAddr
  topAddr := state.topAddr

/-- Canonical state roundtrips, re-exported for this relation theorem. -/
theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

/-- Canonical context roundtrip, re-exported for this relation theorem. -/
theorem holFmapAsFiniteSupportRelationWitness_PanGlobalsContextExact
    {width : Nat} [NeZero width] (context : PanGlobalsContextExact width) :
    PanGlobalsContextExact.ofBroad (PanGlobalsContextExact.toBroad context) = context :=
  PanGlobalsContextExact.holFmapAsFiniteSupportWitness context

/-- Original HOL1564 implication: replacing both FFI states preserves the
    same relation flag, with no additional premise on the new FFI state.
    NOT an exact port (tag withdrawn in task 169): HOL's typed capture gives
    `x :γ ffi_state` with the replacement host γ independent of the state's
    `'ffi`, so the update relates states of different carriers; Lean's
    `PanSemStateFiniteExact width σ` fixes the host at σ. The implication holds
    at the fixed-host instance only. -/
theorem stateRelChangeFfiHOL {width : Nat} {σ : Type} [NeZero width]
    (context : PanGlobalsContextExact width)
    (source target : PanSemStateFiniteExact width σ) (flag : Bool)
    (ffi : HolFfiState σ) :
    panGlobalsStateRelHOLExact flag context source target →
      panGlobalsStateRelHOLExact flag context {source with ffi := ffi} {target with ffi := ffi} := by
  intro hrel
  rcases hrel with ⟨ht, hl, hb, hbe, he, hc, hs, hts, hg, hgw, hm, hsh, hmem, _, hcode, hd⟩
  exact ⟨ht, hl, hb, hbe, he, hc, hs, hts, hg, hgw, hm, hsh, hmem, rfl, hcode, hd⟩

/-- HOL `state_rel_change_ffi` with an independent replacement FFI host type:
    replacing both states' FFI fields with the same `x : γ ffi_state` preserves
    `state_rel`, since the relation only equates the two FFI fields. The
    `flag` binder is first in HOL's `ls' ctxt s t x` order. Length note: HOL
    is 6 lines from the Theorem line through QED (1564-1569). Lean is 11 lines
    for the theorem plus the 16-line `panStateWithFfi` helper (27 lines total,
    about 4.5x, disclosed over 2x). -/
@[hol "cakeml/pancake/proofs/pan_globalsProofScript.sml" "state_rel_change_ffi"
  (fmap_as_finite_support_relation :=
    [PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
     PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes,
     PanGlobalsContextExact.globals])
  (words_as_type_indexed_bitvec)]
theorem stateRelChangeFfiGenericHOL {width : Nat} [NeZero width]
    {β : Type} {γ : Type} (flag : Bool) (context : PanGlobalsContextExact width)
    (source target : PanSemStateFiniteExact width β)
    (x : HolFfiState γ) :
    panGlobalsStateRelHOLExact flag context source target →
      panGlobalsStateRelHOLExact flag context
        (panStateWithFfi source x) (panStateWithFfi target x) := by
  intro hrel
  rcases hrel with ⟨ht, hl, hb, hbe, he, hc, hs, hts, hg, hgw, hm, hsh, hmem, _, hcode, hd⟩
  dsimp only [panGlobalsStateRelHOLExact, panStateWithFfi]
  exact ⟨ht, hl, hb, hbe, he, hc, hs, hts, hg, hgw, hm, hsh, hmem, rfl, hcode, hd⟩

end Flapjack.PanGlobalsStateRelationFfi
