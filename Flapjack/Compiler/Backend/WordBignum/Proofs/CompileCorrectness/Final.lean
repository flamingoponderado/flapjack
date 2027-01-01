module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness.Arith
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness.LoadStore
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness.Loop
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness.Rec

@[expose] public section

/-! The assembled `compile_thm` of `word_bignumProofScript.sml`. -/

namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc
open Flapjack.SetSep

namespace FinalSupport

theorem holFmapAsFiniteSupportRelationWitness_MiniState {width : Nat} [NeZero width] :
    (∀ s : MiniStateBroad width, (MiniState.ofBroad s).toBroad = s) ∧
      (∀ s : MiniState width, MiniState.ofBroad s.toBroad = s) :=
  Flapjack.Compiler.Backend.WordBignum.holFmapAsFiniteSupportWitness

theorem holFmapAsFiniteSupportRelationWitness_WordSemStateFiniteExact
    {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
      (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end FinalSupport

private theorem compilePost_of_eval {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s1 : MiniState width)
    (prog : Mini (BitVec width)) (s2 : Sum (MiniState width) (MiniState width)) :
    Eval rec s1 prog s2 →
      CompilePost (width := width) (β := β) (C := C) (F := F) rec s1 prog s2 := by
  intro h
  induction h with
  | skip r s => exact compilePost_skip r s
  | «continue» r s => exact compilePost_continue r s
  | delete r vs s => exact compilePost_delete r vs s
  | assign r s x n hpre => exact compilePost_assign r s x n hpre
  | seq r s1 s2 s3 p1 p2 h1 h2 ih1 ih2 =>
      exact compilePost_seq r s1 s2 s3 p1 p2 ih1 ih2
  | ite rec s1 cmp r ri p1 p2 s2 hreg hri h ih =>
      exact compilePost_if rec s1 s2 cmp r ri p1 p2 hreg hri ih
  | load rec s r i a w hpre => exact compilePost_load rec s r i a w hpre
  | store rec s r i w wr hpre => exact compilePost_store rec s r i w wr hpre
  | swap r s => exact compilePost_swap r s
  | add n1 n2 n3 n4 n5 r s r1 r2 hpre =>
      exact compilePost_add r s n1 n2 n3 n4 n5 r1 r2 hpre
  | sub r s n1 n2 n3 n4 n5 r1 r2 hpre =>
      exact compilePost_sub r s n1 n2 n3 n4 n5 r1 r2 hpre
  | mul r s n1 n2 n3 n4 hpre => exact compilePost_mul r s n1 n2 n3 n4 hpre
  | div r s n1 n2 n3 n4 n5 hpre => exact compilePost_div r s n1 n2 n3 n4 n5 hpre
  | loop r s1 p vs s2 rec h hclock ih =>
      exact compilePost_loop r s1 s2 p vs rec hclock ih
  | recurse s1 saveRegs vs p s2 s3 h hcopy hclock ih =>
      exact compilePost_recurse s1 s2 s3 saveRegs vs p hclock hcopy ih
  | loopBodyReturn r s1 p s2 h ih =>
      exact compilePost_loopBodyRet r s1 s2 p ih
  | loopBodyContinue r s1 s2 s3 p h1 hclock h2 ih1 ih2 =>
      exact compilePost_loopBodyCont r s1 s2 s3 p hclock ih1 ih2

/-- HOL `compile_thm` (`word_bignumProofScript.sml:682-1250`): correctness of the
total bignum mini-language compiler. The explicit binders follow HOL's order:
`rec s1 prog s2`, then the free `t0 frame`, the `Eval` premise, and the inner
`n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9` with one conjunction hypothesis.
The finite-map relation qualifier covers `MiniState.regs` and
`WordSemStateFiniteExact.store`, and words use the positive-width `BitVec`
translation. As a dependent of the evaluator it inherits the reviewed
`reals_as_rational_cuts` assumption (docs/SOUNDNESS.md item 8) without using a
real rendering itself. Length note: HOL is 569 lines (682-1250), Lean is 4356
lines across the CompileCorrectness modules (about 7.7x including helpers). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "compile_thm"
  (fmap_as_finite_support_relation :=
    [MiniState.regs, WordSemStateFiniteExact.store])
  (words_as_type_indexed_bitvec)]
theorem compile_thm {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s1 : MiniState width)
    (prog : Mini (BitVec width)) (s2 : Sum (MiniState width) (MiniState width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop) :
    Eval rec s1 prog s2 →
    ∀ (n l i : Nat) (cs : CodeAcc width)
      (p1 : WordLangProgHOL (BitVec width)) (l1 i1 : Nat) (cs1 : CodeAcc width)
      (cs2 : β × List (CodeEntry width))
      (t1 : WordSemStateFiniteExact width C F) (retVal : WordLocW width)
      (p9 : WordLangProgHOL (BitVec width)),
      (compile n l i cs prog = (p1, l1, i1, cs1) ∧
        stateRel s1 t1 cs2 t0 frame ∧ 0 < i ∧ syntaxOk prog ∧
        codeSubset cs1 cs2 ∧
        (∀ body : Mini (BitVec width), rec = some body →
          ∃ (l i : Nat) (cs : CodeAcc width)
            (p1 : WordLangProgHOL (BitVec width)) (l1 i1 : Nat)
            (cs1 : CodeAcc width),
            compile n l i cs body = (p1, l1, i1, cs1) ∧
              0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
              sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
        (∀ body : Mini (BitVec width), prog = .loopBody body →
          p9 = .return 0 [0] ∧
            sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
        WordSemStateFiniteExact.getVar 0 t1 = some retVal ∧
        goodDimindex width) →
      ∃ (t2 : WordSemStateFiniteExact width C F)
        (res : Option (WordSemResult width) × WordSemStateFiniteExact width C F),
        WordSemStateFiniteExact.evaluate (.seq p1 p9) t1 = res ∧
        match s2 with
        | .inr s =>
            res = WordSemStateFiniteExact.evaluate p9 t2 ∧
              0 < i1 ∧ t2.stack = t1.stack ∧
              WordSemStateFiniteExact.getVar 0 t2 = some retVal ∧
              stateRel s t2 cs2 t0 frame ∧ t2.code = t1.code
        | .inl s =>
            res = WordSemStateFiniteExact.evaluate
                (.call none (some n) [0] none) t2 ∧
              0 < i1 ∧ t2.stack = t1.stack ∧
              WordSemStateFiniteExact.getVar 0 t2 = some retVal ∧
              stateRel s t2 cs2 t0 frame ∧ t2.code = t1.code := by
  intro hEval
  have hpost := compilePost_of_eval (width := width) (β := β) (C := C) (F := F)
    rec s1 prog s2 hEval
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 hpre
  exact hpost n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre

end Flapjack.Compiler.Backend.WordBignum
