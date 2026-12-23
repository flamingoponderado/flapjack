module

public import Flapjack.Compiler.Backend.Semantics.BvlSem.State
public import Flapjack.Compiler.Backend.Bvi.Syntax
public import Flapjack.SemanticPrimitivesHOL

@[expose] public section

/-! Runtime result and state carriers for the BVI semantics. -/
namespace Flapjack.Compiler.Backend.BviSem
open Flapjack.Compiler.Backend.BvlSem

/-- The source exception payload distinguishes a raised value from returns. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "exn_or_ret"]
inductive ExnOrRet where
  | exn : Value → ExnOrRet
  | ret : List Value → ExnOrRet

/-- The source BVI evaluator result carrier. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "bvi_result"]
abbrev BviResult := Flapjack.SemanticPrimitivesHOL.Result (List Value) ExnOrRet

/-- Compiler callback over labeled BVI programs. -/
abbrev Compiler (C : Type) := C → List (Nat × Nat × Bvi.Exp) →
  Option (List (BitVec 8) × List (BitVec 64) × C)

/-- Future compiler configurations and labeled BVI programs. -/
abbrev CompileOracle (C : Type) := Nat → C × List (Nat × Nat × Bvi.Exp)

/-- BVI state with the source sparse-tree code and canonical reference map. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "state"
  (fmap_as_finite_support := [refs])]
structure BviState (C F : Type) where
  refs : HolFiniteMapExact Nat (Ref Value)
  clock : Nat
  global : Option Nat
  compile : Compiler C
  compileOracle : CompileOracle C
  code : Spt (Nat × Bvi.Exp)
  ffi : HolFfiState F

/-- Explicit lookup-and-support view of a BVI state. -/
structure BviStateBroad (C F : Type) where
  refs : Nat → Option (Ref Value)
  refsFiniteSupport : ∃ keys : List Nat, ∀ key, refs key ≠ none → key ∈ keys
  clock : Nat
  global : Option Nat
  compile : Compiler C
  compileOracle : CompileOracle C
  code : Spt (Nat × Bvi.Exp)
  ffi : HolFfiState F

/-- Expose the canonical reference map as lookup and finite support. -/
def BviState.toBroad {C F : Type} (s : BviState C F) : BviStateBroad C F :=
  ⟨s.refs.lookup, s.refs.finiteSupport, s.clock, s.global, s.compile, s.compileOracle, s.code, s.ffi⟩

/-- Reconstruct a canonical BVI state from its explicit map view. -/
def BviState.ofBroad {C F : Type} (s : BviStateBroad C F) : BviState C F :=
  ⟨⟨s.refs, s.refsFiniteSupport⟩, s.clock, s.global, s.compile, s.compileOracle, s.code, s.ffi⟩

/-- The BVI state and explicit finite-support view roundtrip. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : BviStateBroad C F, (BviState.ofBroad s).toBroad = s) ∧
      (∀ s : BviState C F, BviState.ofBroad s.toBroad = s) := by
  constructor
  · intro s; cases s; rfl
  · intro s; cases s with | mk refs clock global compile oracle code ffi => cases refs; rfl

/-- Decrement the BVI clock with natural-number subtraction. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "dec_clock_def"
  (fmap_as_finite_support := [refs])]
def decClock {C F : Type} (n : Nat) (s : BviState C F) : BviState C F :=
  { s with clock := s.clock - n }

/-- Initial BVI state with empty references and no global pointer. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "initial_state_def"
  (fmap_as_finite_support := [refs])]
def initialState {C F : Type} (ffi : HolFfiState F) (code : Spt (Nat × Bvi.Exp))
    (oracle : CompileOracle C) (compiler : Compiler C) (clock : Nat) : BviState C F :=
  ⟨HolFiniteMapExact.empty, clock, none, compiler, oracle, code, ffi⟩

/-- Clamp the returned state's clock by the incoming clock. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "fix_clock_def"
  (fmap_as_finite_support := [refs])]
def fixClock {C F D G R : Type} (s : BviState C F) (result : R × BviState D G) : R × BviState D G :=
  (result.1, { result.2 with clock := min s.clock result.2.clock })

/-- Original `LESS_EQ_dec_clock[local]` (`bviSemScript.sml:36`): a clock
    bounded by a decremented clock is bounded by the original one.  Untagged,
    a proof stepping stone like HOL's `[local]` declaration. -/
private theorem lessEq_decClock {C F : Type} (r : BviState C F) (x : Nat) (s : BviState C F) :
    r.clock ≤ (decClock x s).clock → r.clock ≤ s.clock := by
  intro h
  simp only [decClock] at h ⊢
  omega

/-- Original `fix_clock_IMP[local]` (`bviSemScript.sml:239`): `fix_clock` never
    raises the returned clock.  Untagged, a proof stepping stone. -/
private theorem fixClock_imp {C F D G R : Type} (s : BviState C F) (x : R × BviState D G)
    (res : R) (s1 : BviState D G) (h : fixClock s x = (res, s1)) :
    s1.clock ≤ s.clock := by
  obtain ⟨r0, st0⟩ := x
  simp only [fixClock, Prod.mk.injEq] at h
  obtain ⟨-, h2⟩ := h
  subst h2
  exact Nat.min_le_left s.clock st0.clock

/-- Original `bvl_to_bvi_def`: copy the shared reference, clock and FFI fields
    from BVL to BVI and leave every other field alone.  The executable BVI
    semantics uses this reviewed conversion; the component laws live in the
    `bviPropsScript` counterpart. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "bvl_to_bvi_def"
  (fmap_as_finite_support_cross_carrier :=
    (src := «BvlSem.State») (dst := BviState) (fields := [refs]))]
def fromBvl {C F : Type} (source : BvlSem.State C F) (target : BviState C F) : BviState C F :=
  { target with refs := source.refs, clock := source.clock, ffi := source.ffi }

/-- The cross-carrier witness for `fromBvl`: the built BVI state carries the
    source BVL state's canonical `refs` map. -/
theorem holFmapAsFiniteSupportCrossCarrierWitness_fromBvl {C F : Type}
    (source : BvlSem.State C F) (target : BviState C F) :
    (fromBvl source target).refs = source.refs := rfl

/-- Apply the same source field update to the explicit lookup views. This
independent operation supports review of the cross-carrier representation. -/
def broadFromBvl {C F : Type} (source : BvlSem.StateBroad C F)
    (target : BviStateBroad C F) : BviStateBroad C F :=
  ⟨source.refs, source.refsFiniteSupport, source.clock, target.global,
    target.compile, target.compileOracle, target.code, source.ffi⟩

/-- Copying fields commutes with forgetting the canonical finite-map carrier. -/
theorem holFmapAsFiniteSupportConversionWitness_fromBvl {C F : Type} (source : BvlSem.State C F) (target : BviState C F) :
    (fromBvl source target).toBroad = broadFromBvl source.toBroad target.toBroad := by
  cases source
  cases target
  rfl

end Flapjack.Compiler.Backend.BviSem
