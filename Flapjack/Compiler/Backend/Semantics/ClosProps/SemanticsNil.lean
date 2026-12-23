module

public import Flapjack.Compiler.Backend.Semantics.ClosSem.Semantics
public import Flapjack.FiniteMap.BroadCodec

@[expose] public section

/-!
# HOL `semantics_nil` (`cakeml/compiler/backend/semantics/closPropsScript.sml`)

The empty program terminates successfully and leaves the FFI event trace
untouched: `semantics ffi maxapp code co cc [] = Terminate Success
ffi.io_events`.  The clocked evaluator returns `(Rval [], s)` for the empty
expression list at every clock, so no clock reports a type error and the
observation is unique.
-/

namespace Flapjack.Compiler.Backend.ClosSem
open Flapjack.SemanticPrimitivesHOL

/-- The empty expression list returns the empty value list and the state it was
    given. -/
private theorem evaluate_nil_exact {C F : Type} (env : List Value) (source : State C F) :
    evaluate ([] : List ClosLang.Exp) env source = (.val [], source) := by
  simp [evaluate]

/-- The supplied code map has the canonical lookup/support roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_semantics_nil_code
    (code : HolFiniteMapExact Nat (Nat × ClosLang.Exp)) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad code)).lookup key = code.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad code)).finiteSupport = code.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad code) = code := by
  cases code
  exact ⟨rfl, rfl, rfl⟩

/-- Original `semantics_nil` (`closPropsScript.sml`): the empty program
    terminates with success and the initial FFI event trace. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "semantics_nil"
  (fmap_as_finite_support_parameters := [code])]
theorem semantics_nil {C F : Type} (ffi : HolFfiState F) (maxApp : Nat)
    (code : HolFiniteMapExact Nat (Nat × ClosLang.Exp)) (oracle : CompileOracle C)
    (compiler : Compiler C) :
    semantics ffi maxApp code oracle compiler [] = .terminate .success ffi.ioEvents := by
  classical
  have noFailure : ¬ ∃ clock,
      (evaluate ([] : List ClosLang.Exp) [] (initialState ffi maxApp code oracle compiler clock)).1
        = .err (.abort .typeError) := by
    rintro ⟨clock, failure⟩
    rw [evaluate_nil_exact] at failure
    simp at failure
  have observed : terminatingObservation ffi maxApp code oracle compiler []
      (.terminate .success ffi.ioEvents) := by
    refine ⟨0, .val [], initialState ffi maxApp code oracle compiler 0, .success, ?_, ?_, ?_⟩
    · exact evaluate_nil_exact [] _
    · simp
    · rfl
  have unique : ∀ behavior, terminatingObservation ffi maxApp code oracle compiler [] behavior →
      behavior = .terminate .success ffi.ioEvents := by
    intro behavior witness
    obtain ⟨clock, result, state, outcome, run, outcomeEq, behaviorEq⟩ := witness
    have runEq : (result, state)
        = (.val [], initialState ffi maxApp code oracle compiler clock) := by
      rw [← run]
      exact evaluate_nil_exact [] _
    obtain ⟨resultEq, stateEq⟩ :=
      (Prod.mk.injEq result state (.val []) (initialState ffi maxApp code oracle compiler clock)).mp
        runEq
    rw [resultEq] at outcomeEq
    simp at outcomeEq
    rw [outcomeEq, stateEq] at behaviorEq
    exact behaviorEq
  unfold semantics
  rw [ite_eq_right noFailure]
  rw [Flapjack.HolLList.holOptionSome_eq_some observed unique]

end Flapjack.Compiler.Backend.ClosSem
