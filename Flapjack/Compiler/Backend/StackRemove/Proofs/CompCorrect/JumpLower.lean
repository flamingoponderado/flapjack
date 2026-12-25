module

public import Flapjack.Compiler.Backend.StackRemove.Proofs.FindCode
public import Flapjack.Compiler.Backend.StackRemove.Proofs.CompCorrect.Control
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section
namespace Flapjack.Compiler.Backend.StackRemove.CompCorrect.JumpLower
open Flapjack Compiler.Backend.StackLang Compiler.Encoders.Asm StackSemEvaluate StackSemStateOps

/-- Canonical owning-state roundtrip; Flapjack representation infrastructure. -/
theorem holFmapAsFiniteSupportRelationWitness_StackSemStateFiniteExact
    {width : Nat} [NeZero width] {C F : Type} :
    (∀ (state : StackSemStateBroad width C F) (h : state.FiniteSupport),
      (StackSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : StackSemStateFiniteExact width C F,
      StackSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  StackSemStateSupport.holFmapAsFiniteSupportWitness

/-- Genuine original JumpLower case: original four premises and only the
actual source operand/comparison/code-lookup/nonzero-clock guarded callee IH.
Every original body-simulation quantifier and result alternative is retained. -/
@[hol "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "comp_correct"
  (fmap_as_finite_support_relation := [StackSemStateFiniteExact.regs,
    StackSemStateFiniteExact.fpRegs, StackSemStateFiniteExact.store])
  (words_as_type_indexed_bitvec)]
theorem compCorrectJumpLower {width : Nat} [NeZero width] {C F : Type}
    (first second label : Nat)
    (source : StackSemStateFiniteExact width C F) (result : Option (StackSemResult width))
    (postSource target : StackSemStateFiniteExact width C F)
    (pointer : Nat) (bounds : BitVec width × BitVec width) (jump : Bool)
    (calleeIH : ∀ (left right : BitVec width) (program : HolProg width),
      getVar first source = some (.word left) → getVar second source = some (.word right) →
      wordCmpHOL .lower left right = true → sptLookup label source.code = some program →
      source.clock ≠ 0 →
      ∀ (r : Option (StackSemResult width)) (post t : StackSemStateFiniteExact width C F)
        (k : Nat) (off : BitVec width × BitVec width) (j : Bool),
      evaluate (program, decClock source) = (r, post) ∧ r ≠ some .error ∧
        stateRelHOL j off k (decClock source) t ∧ StackProps.regBound program k →
      ∃ clock postTarget,
        evaluate (comp j off k program, {t with clock := clock + t.clock}) = (r, postTarget) ∧
        (match r with
         | some (.halt _) | some .timeOut | some (.finalFFI _) => postTarget.ffi = post.ffi
         | _ => stateRelHOL j off k post postTarget))
    (hypothesis : evaluate (.jumpLower first second label, source) = (result, postSource) ∧
      result ≠ some .error ∧ stateRelHOL jump bounds pointer source target ∧
      StackProps.regBound (.jumpLower first second label : HolProg width) pointer) :
    ∃ clock postTarget,
      evaluate (comp jump bounds pointer (.jumpLower first second label),
        {target with clock := clock + target.clock}) = (result, postTarget) ∧
      (match result with
       | some (.halt _) | some .timeOut | some (.finalFFI _) => postTarget.ffi = postSource.ffi
       | _ => stateRelHOL jump bounds pointer postSource postTarget) := by
  rcases hypothesis with ⟨sourceRun, notError, relation, bound⟩
  change first < pointer ∧ second < pointer at bound
  have readFirst := RelationLaws.stateRelGetVar jump bounds pointer first source target ⟨relation, bound.1⟩
  have readSecond := RelationLaws.stateRelGetVar jump bounds pointer second source target ⟨relation, bound.2⟩
  change source.regs.lookup first = target.regs.lookup first at readFirst
  change source.regs.lookup second = target.regs.lookup second at readSecond
  have clocks : target.clock = source.clock := relation.2.2.2.2.2.2.2.2.1
  rw [evaluate_jumpLower] at sourceRun
  case_eqs at sourceRun
  · rename_i _o1 _o2 xw yw hfirst hsecond hlower _o3 prog hfind hzero
    have targetFirst : target.regs.lookup first = some (.word xw) := readFirst.symm.trans hfirst
    have targetSecond : target.regs.lookup second = some (.word yw) := readSecond.symm.trans hsecond
    have hlookup : sptLookup label source.code = some prog := by
      simpa [StackSemControl.findCode] using hfind
    obtain ⟨targetLookup, _⟩ :=
      FindCode.codeLookup jump bounds pointer label source target prog relation hlookup
    refine ⟨0, emptyEnv target, ?_, ?_⟩
    · simpa only [comp, Nat.zero_add] using
        (evaluate_jumpLower first second label target).trans (by
          simp only [getVar, targetFirst, targetSecond, hlower, ite_true,
            StackSemControl.findCode, targetLookup, clocks, hzero])
    · exact (RelationLaws.stateRelConst jump bounds pointer source target relation).2.2.2.2.1
  · rename_i _o4 _o3 xw yw hfirst hsecond hlower _o2 prog hfind hnonzero
      _pair res s1 hbody hbad
    have targetFirst : target.regs.lookup first = some (.word xw) := readFirst.symm.trans hfirst
    have targetSecond : target.regs.lookup second = some (.word yw) := readSecond.symm.trans hsecond
    have hlookup : sptLookup label source.code = some prog := by
      simpa [StackSemControl.findCode] using hfind
    obtain ⟨targetLookup, bodyBound⟩ :=
      FindCode.codeLookup jump bounds pointer label source target prog relation hlookup
    obtain ⟨clock, postTarget, targetRun, postRelation⟩ :=
      calleeIH xw yw prog hfirst hsecond hlower hlookup hnonzero res s1
        (decClock target) pointer bounds jump
        ⟨hbody, notError, RelationLaws.stateRelDecClock jump bounds pointer source target relation,
          bodyBound⟩
    refine ⟨clock, postTarget, ?_, ?_⟩
    swap
    · cases res with
      | none => exact postRelation
      | some r =>
        cases r
        all_goals exact postRelation
    have nonzero : clock + target.clock ≠ 0 := by omega
    have clockEq : decClock { target with clock := clock + target.clock } =
        { decClock target with clock := clock + (decClock target).clock } := by
      simp only [decClock]
      congr 1
      omega
    simp only [comp]
    rw [evaluate_jumpLower]
    simp only [getVar, targetFirst, targetSecond, StackSemControl.findCode,
      targetLookup, hlower, ite_true, nonzero, ite_false]
    rw [clockEq, targetRun]
    simp [hbad]
  · rename_i _o1 _o2 xw yw hfirst hsecond hlower
    have targetFirst : target.regs.lookup first = some (.word xw) := readFirst.symm.trans hfirst
    have targetSecond : target.regs.lookup second = some (.word yw) := readSecond.symm.trans hsecond
    refine ⟨0, target, ?_, relation⟩
    simpa only [comp, Nat.zero_add] using
      (evaluate_jumpLower first second label target).trans (by
        simp [getVar, targetFirst, targetSecond, hlower])
end Flapjack.Compiler.Backend.StackRemove.CompCorrect.JumpLower
