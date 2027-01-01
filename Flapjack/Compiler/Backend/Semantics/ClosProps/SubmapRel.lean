module

public import Flapjack.Compiler.Backend.Semantics.ClosSem.State
public import Flapjack.Compiler.Backend.BackendProps.OracleMonotonic
public import Flapjack.FiniteMap.SubmapExact
public import Flapjack.FiniteMap.DomainExact

@[expose] public section

/-! Closure-state relations for code-map extension. -/
namespace Flapjack.Compiler.Backend.ClosSem
open Flapjack Flapjack.SemanticPrimitivesHOL Flapjack.Compiler.Backend.BackendProps

namespace SubmapRelPort
/-- The state carrier uses the canonical finite-map representation. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ state : StateBroad C F, (State.ofBroad state).toBroad = state) ∧
      (∀ state : State C F, State.ofBroad state.toBroad = state) :=
  ClosSem.holFmapAsFiniteSupportWitness
end SubmapRelPort

/-- Labels installed by an oracle entry. -/
def oracleCodeNames {C : Type} (entry : C × (List ClosLang.Exp × List (Nat × Nat × ClosLang.Exp))) : Set Nat :=
  { key | key ∈ entry.2.2.map Prod.fst }

/-- The target has a larger code map, and future oracle labels follow it. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "SUBMAP_rel_def"
  (fmap_as_finite_support := [refs, code])]
def CodeExtension {C F : Type} (source target : State C F) : Prop :=
  target = { source with code := target.code } ∧ source.code.submap target.code ∧
    oracleMonotonic oracleCodeNames (· < ·) target.code.domain source.compileOracle

/-- Original `SUBMAP_refs_clocks_eqs` (`closPropsScript.sml:3426`): a safe
code extension keeps the reference map and the clock equal. Length note: HOL
is 5 lines (3426-3430), Lean is 8 lines (about 1.6x). -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "SUBMAP_refs_clocks_eqs"
  (fmap_as_finite_support := [refs, code])]
theorem submapRefsClocksEqs {C F : Type} (s1 s2 : State C F)
    (h : CodeExtension s1 s2) :
    s1.refs = s2.refs ∧ s1.clock = s2.clock := by
  constructor
  · have field := congrArg State.refs h.1
    simpa using field.symm
  · have field := congrArg State.clock h.1
    simpa using field.symm

/-- Original `SUBMAP_dec_clock` (`closPropsScript.sml:3432`): decrementing both
sides of a safe code extension by one preserves the extension. Length note:
HOL is 5 lines (3432-3436), Lean is 7 lines (about 1.4x). -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "SUBMAP_dec_clock"
  (fmap_as_finite_support := [refs, code])]
theorem submapDecClock {C F : Type} (s1 s2 : State C F)
    (h : CodeExtension s1 s2) :
    CodeExtension (decClock 1 s1) (decClock 1 s2) := by
  obtain ⟨heq, hsub, horacle⟩ := h
  refine ⟨?_, hsub, ?_⟩
  · simpa [decClock] using congrArg (fun st : State C F => decClock 1 st) heq
  · simpa [decClock] using horacle

end Flapjack.Compiler.Backend.ClosSem
