module

public import Flapjack.Compiler.Backend.ClosInterp.Proofs.EvaluateBasic

@[expose] public section

/-! Clock-bounded induction hypothesis used by the interpreter-insertion
correctness proof. The evaluator and state relation are proof-side and await
full cross-language review. -/
namespace Flapjack.Compiler.Backend.ClosInterp
open Flapjack.SemanticPrimitivesHOL

/-- Evaluations and applications with at most the given clock are simulated
in related interpreter states, possibly with additional target clock. This
remains untagged: the finite-map qualifier cannot identify the imported state
carrier from this definition's signature, which mentions it only in the body. -/
def InterpAssum (C F : Type) (bound : Nat) : Prop :=
  (∀ (expressions : List ClosLang.Exp) (source : ClosSem.State C F)
      (env : List ClosSem.Value) (target : ClosSem.State C F)
      (result : Result (List ClosSem.Value) ClosSem.Value) (sourceFinal : ClosSem.State C F),
    source.clock ≤ bound ∧
    ClosSem.evaluate expressions env source = (result, sourceFinal) ∧
    result ≠ .err (.abort .typeError) → StateRel source target →
    ∃ extra targetFinal,
      ClosSem.evaluate expressions env { target with clock := extra + target.clock } = (result, targetFinal) ∧
      StateRel sourceFinal targetFinal) ∧
  (∀ (args : List ClosSem.Value) (source : ClosSem.State C F) (location : Option Nat)
      (function : ClosSem.Value) (target : ClosSem.State C F)
      (result : Result (List ClosSem.Value) ClosSem.Value) (sourceFinal : ClosSem.State C F),
    source.clock ≤ bound ∧
    ClosSem.evaluateApp location function args source = (result, sourceFinal) ∧
    result ≠ .err (.abort .typeError) → StateRel source target →
    ∃ extra targetFinal,
      ClosSem.evaluateApp location function args { target with clock := extra + target.clock } = (result, targetFinal) ∧
      StateRel sourceFinal targetFinal)

/-- A clock-bounded simulation is available at every smaller bound. -/
@[hol "cakeml/compiler/backend/proofs/clos_interpProofScript.sml" "interp_assum_leq"]
theorem interpAssum_le {C F : Type} {larger smaller : Nat}
    (bounds : InterpAssum C F larger ∧ smaller ≤ larger) : InterpAssum C F smaller := by
  obtain ⟨assumption, bound⟩ := bounds
  constructor
  · intro expressions source env target result sourceFinal sourceRun related
    exact assumption.1 expressions source env target result sourceFinal
      ⟨Nat.le_trans sourceRun.1 bound, sourceRun.2.1, sourceRun.2.2⟩ related
  · intro args source location function target result sourceFinal sourceRun related
    exact assumption.2 args source location function target result sourceFinal
      ⟨Nat.le_trans sourceRun.1 bound, sourceRun.2.1, sourceRun.2.2⟩ related

end Flapjack.Compiler.Backend.ClosInterp
