module

public import Flapjack.Compiler.Backend.BvlInline.Proofs.LetOpCalls
public import Flapjack.Compiler.Backend.BvlInline.Proofs.Semantics

@[expose] public section


/-! Whole-program observations of the let-operation and handler pipeline. -/
namespace Flapjack.Compiler.Backend.BvlInline.Proofs
open Flapjack.Compiler.Backend.BvlSem
open Flapjack.SemanticPrimitivesHOL (Result)

namespace LetCallCarrier
/-- Canonical BVL reference-map state representation roundtrip. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : StateBroad C F, (State.ofBroad s).toBroad = s) ∧
      (∀ s : Flapjack.Compiler.Backend.BvlSem.State C F, State.ofBroad s.toBroad = s) :=
  BvlSem.holFmapAsFiniteSupportWitness
end LetCallCarrier

/-- The initial call is simulated with the same result, FFI state, and clock. -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "let_evaluate_Call"
  (fmap_as_finite_support := [refs])]
theorem letEvaluateCall {C F : Type} (splitSeq : Bool) (limit start clock : Nat)
    (ffi : HolFfiState F) (program : Spt (Nat × Bvl.Exp))
    (oracle : CompileOracle C) (compiler : Compiler C)
    (result : Result (List Value) Value) (final : Flapjack.Compiler.Backend.BvlSem.State C F)
    (premises : evaluateTuple ([.call 0 (some start) []], [],
        initialState ffi program oracle (letOpCompiler splitSeq limit compiler) clock) = (result, final) ∧
      result ≠ .err (.abort .typeError)) :
    ∃ targetFinal : Flapjack.Compiler.Backend.BvlSem.State C F,
      evaluateTuple ([.call 0 (some start) []], [],
        initialState ffi (sptMap (letOpt splitSeq limit) program)
          (letOpOracle splitSeq limit oracle) compiler clock) = (result, targetFinal) ∧
      targetFinal.ffi = final.ffi ∧ final.clock = targetFinal.clock := by
  obtain ⟨run, safe⟩ := premises
  let source := initialState ffi program oracle (letOpCompiler splitSeq limit compiler) clock
  let target := initialState ffi (sptMap (letOpt splitSeq limit) program)
    (letOpOracle splitSeq limit oracle) compiler clock
  have related : letStateRel splitSeq limit source target := by
    constructor <;> rfl
  obtain ⟨targetFinal, targetRun, finalRel⟩ :=
    evaluateLetOp [.call 0 (some start) []] [] source result target final splitSeq limit
      ⟨related, run, safe⟩
  have fields := finalRel.1
  refine ⟨targetFinal, ?_, ?_, ?_⟩
  · simpa [target, letOp, letOpList, letOpOne] using targetRun
  · simpa using congrArg (fun state : State C F => state.ffi) fields
  · simpa using (congrArg (fun state : State C F => state.clock) fields).symm

/-- At each safe clock, the mapped program has the same result and I/O
events as the source program. -/
theorem letOp_initialObservation {C F : Type} (splitSeq : Bool) (limit start clock : Nat)
    (ffi : HolFfiState F) (program : Spt (Nat × Bvl.Exp))
    (oracle : CompileOracle C) (compiler : Compiler C)
    (safe : (evaluate [.call 0 (some start) []] []
      (initialState ffi program oracle (letOpCompiler splitSeq limit compiler) clock)).1 ≠
        .err (.abort .typeError)) :
    initialObservation ffi
      (sptMap (fun (arity, body) => (arity, letOpTransform splitSeq limit arity body)) program)
      (letOpOracle splitSeq limit oracle) compiler start clock =
    initialObservation ffi program oracle (letOpCompiler splitSeq limit compiler) start clock := by
  let source := initialState ffi program oracle (letOpCompiler splitSeq limit compiler) clock
  let target := initialState ffi
    (sptMap (fun (arity, body) => (arity, letOpTransform splitSeq limit arity body)) program)
    (letOpOracle splitSeq limit oracle) compiler clock
  let run := evaluate [.call 0 (some start) []] [] source
  obtain ⟨targetFinal, targetRun, ffiEq, _⟩ :=
    letEvaluateCall splitSeq limit start clock ffi program oracle compiler run.1 run.2
      ⟨by simp [source, run, evaluateTuple], safe⟩
  have transformEq : (fun (arity, body) => (arity, letOpTransform splitSeq limit arity body)) =
      letOpt splitSeq limit := by
    funext entry
    obtain ⟨arity, body⟩ := entry
    rfl
  have targetRun' : evaluate [.call 0 (some start) []] [] target = (run.1, targetFinal) := by
    simpa only [target, transformEq, evaluateTuple] using targetRun
  simp [initialObservation, source, target, run, targetRun', ffiEq]

/-- The combined let-operation and handler transformation preserves the
complete behavior of any non-failing initial program, including divergent
I/O traces. The statement follows the typed HOL local theorem and its mapping
of the oracle and compiler callbacks.
Length note: HOL 200 lines; Lean 34 lines plus 99 lines of helper declarations
(letOp_initialObservation, semantics_eq_clockSemantics and the clock
observation helpers), 133 lines total (about 0.7x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "semantics_let_op"]
theorem letOp_semantics {C F : Type} (ffi : HolFfiState F)
    (program : Spt (Nat × Bvl.Exp)) (oracle : CompileOracle C)
    (splitSeq : Bool) (limit : Nat) (compiler : Compiler C) (start : Nat)
    (nonFail : BvlSem.semantics ffi program oracle
      (letOpCompiler splitSeq limit compiler) start ≠ .fail) :
    BvlSem.semantics ffi
        (sptMap (letOpt splitSeq limit) program)
        ((Prod.map id (List.map (Prod.map id (letOpt splitSeq limit)))) ∘ oracle)
        compiler start =
      BvlSem.semantics ffi program oracle
        (letOpCompiler splitSeq limit compiler) start := by
  have safe := (BvlSem.semantics_ne_fail_iff ffi program oracle
    (letOpCompiler splitSeq limit compiler) start).1 nonFail
  have oracleEq :
      (Prod.map id (List.map (Prod.map id (letOpt splitSeq limit)))) ∘ oracle =
      letOpOracle splitSeq limit oracle := by
    funext index
    simp only [Function.comp_apply, letOpOracle, Prod.map, id]
    congr 1
  have transformEq :
      (fun (arity, body) => (arity, letOpTransform splitSeq limit arity body)) =
      letOpt splitSeq limit := by
    funext entry
    obtain ⟨arity, body⟩ := entry
    rfl
  have observations : initialObservation ffi
      (sptMap (fun (arity, body) => (arity, letOpTransform splitSeq limit arity body)) program)
      (letOpOracle splitSeq limit oracle) compiler start =
      initialObservation ffi program oracle (letOpCompiler splitSeq limit compiler) start := by
    funext clock
    exact letOp_initialObservation splitSeq limit start clock ffi program oracle compiler (safe clock)
  rw [oracleEq]
  rw [← transformEq]
  simp only [semantics_eq_clockSemantics, observations]

end Flapjack.Compiler.Backend.BvlInline.Proofs
