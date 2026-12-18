module

public import Flapjack.Pancake.Proofs.CrepInline

@[expose] public section

namespace Flapjack.CrepInlineExact
namespace EvaluateBasicsSupport

/-- Flapjack-specific re-export of the canonical state carrier roundtrip. -/
theorem holFmapAsFiniteSupportRelationWitness_CrepSemHOLState
    {width : Nat} [NeZero width] {σ : Type} :
    (∀ (state : CrepSemBroadState width σ) (h : state.FiniteSupport),
        (CrepSemBroadState.ofBroad state h).toBroad = state) ∧
    (∀ state : CrepSemHOLState width σ,
        CrepSemBroadState.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  CrepSemHOLState.holFmapAsFiniteSupportWitness

end EvaluateBasicsSupport

/-- Exact HOL `evaluate_is_total`
    (`cakeml/pancake/proofs/crep_inlineProofScript.sml`): every program has
    some result and final state. HOL proves this by `recInduct evaluate_ind`
    because its `evaluate` is a recursive definition; the Lean rendering
    `evalCrepSemHOLProgExact` returns the `(result, state)` pair directly, so
    the same statement follows from the pair's own existence. The binders keep
    HOL's order (`p` then `s`), and the two independent type variables are the
    word width and the FFI host type. -/
@[hol "cakeml/pancake/proofs/crep_inlineProofScript.sml" "evaluate_is_total"
  (fmap_as_finite_support_relation :=
    [CrepSemHOLState.locals, CrepSemHOLState.globals, CrepSemHOLState.code])
  (words_as_type_indexed_bitvec)]
theorem evaluateIsTotalExact {width : Nat} [NeZero width] {σ : Type}
    (p : CrepProgHOL width) (s : CrepSemHOLState width σ) :
    ∃ r s', evalCrepSemHOLProgExact s p = (r, s') :=
  ⟨_, _, rfl⟩

/-- Exact HOL `evaluate_replicate_const`
    (`cakeml/pancake/proofs/crep_inlineProofScript.sml`): mapping the exact
    evaluator over `n` constant-zero expressions yields the list of `n` zero
    words. HOL's `OPT_MMAP` is the shared `List.mapM` rendering (see the tagged
    `optMmapCongHOL` for HOL `OPT_MMAP_CONG`), `Const`/`Word` are the exact
    `CrepExpHOL`/`HolWordLab` constructors, and the zero word is the
    width-indexed `BitVec width`. The statement keeps HOL's binder order (`n`
    then the state) and its two independent type variables (the word width and
    the FFI host type). The proof is HOL's own one-step `Induct`/`fs [eval_def]`
    split, written as an explicit `zero`/`succ` induction. -/
@[hol "cakeml/pancake/proofs/crep_inlineProofScript.sml" "evaluate_replicate_const"
  (fmap_as_finite_support_relation :=
    [CrepSemHOLState.locals, CrepSemHOLState.globals, CrepSemHOLState.code])
  (words_as_type_indexed_bitvec)]
theorem evaluateReplicateConstExact {width : Nat} [NeZero width] {σ : Type}
    (n : Nat) (s : CrepSemHOLState width σ) :
    (List.replicate n (.const (0 : BitVec width))).mapM (evalCrepSemHOLExp s) =
      some (List.replicate n (.word (0 : BitVec width))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ]
      simp only [List.mapM_cons, evalCrepSemHOLExp, ih]
      rfl

end Flapjack.CrepInlineExact
