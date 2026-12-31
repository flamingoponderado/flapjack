module

public import Flapjack.Compiler.Backend.Semantics.WordSem.EvaluateInd
public import Flapjack.Compiler.Backend.WordBignum.Proofs.StateRel
public import Flapjack.Compiler.Backend.WordBignum.Helpers
public import Flapjack.Compiler.Backend.Semantics.WordSem.Env

@[expose] public section

/-! The wordSem evaluation lemmas of
`cakeml/compiler/backend/proofs/word_bignumProofScript.sml` (the
`evaluate_*` theorem group). They are stated over the exact `wordSem`
evaluator, so the finite-map state carrier is named by the qualifier on each
tagged declaration. -/

namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack

namespace WordSemEvaluateLemmasSupport

/-- Same-module canonical finite-support witness for the `fpRegs`/`store`
    fields named by the tagged lemmas of this module. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
      (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end WordSemEvaluateLemmasSupport

/-- HOL `evaluate_Seq_Seq` (`word_bignumProofScript.sml:345`): sequencing is
associative on the wordSem evaluator. HOL's proof inducts over `p1` after
rebinding `evaluate_def`; Lean does not need the induction because the rebound
`Seq` clause is pure plumbing on the `evaluate p1` result, so it expands both
sides and splits on that result and on `evaluate p2`. -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "evaluate_Seq_Seq"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem evaluate_seqSeq {width : Nat} [NeZero width] {C F : Type}
    (p1 p2 p3 : WordLangProgHOL (BitVec width)) (t1 : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate (.seq p1 (.seq p2 p3)) t1 =
      WordSemStateFiniteExact.evaluate (.seq (.seq p1 p2) p3) t1 := by
  have hseq := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hseq, hseq, hseq]
  cases h1 : WordSemStateFiniteExact.evaluate p1 t1 with
  | mk res s1 =>
    cases res with
    | none =>
      cases h2 : WordSemStateFiniteExact.evaluate p2 s1 with
      | mk res2 s2 =>
        cases res2 <;> simp_all
    | some r =>
      simp

/-- HOL `evaluate_SeqTemp` (`word_bignumProofScript.sml:454`): when the
`SeqTemp` source register is a live temporary register, the sequence evaluates
as the body with that register copied into the destination; otherwise the
statement is the trivial rewrite-to-itself that HOL writes. HOL's guard
`Temp (n2w r) IN FDOM t.store` keeps its domain form (`∈ … .dom`), and
`t.store ' Temp (n2w r)` is the reviewed `holFapply`. -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "evaluate_SeqTemp"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem evaluate_seqTemp {width : Nat} [NeZero width] {C F : Type}
    (i r : Nat) (p : WordLangProgHOL (BitVec width)) (t : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate (seqTemp i r p) t =
      if (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom then
        WordSemStateFiniteExact.evaluate p
          (WordSemStateFiniteExact.setVar i
            (holFapply t.store (.temp (BitVec.ofNat 5 r))) t)
      else WordSemStateFiniteExact.evaluate (seqTemp i r p) t := by
  unfold seqTemp
  have hseq := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hasg := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.1
  rw [hseq, hasg]
  simp only [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getStore]
  cases hl : t.store.lookup (.temp (BitVec.ofNat 5 r)) with
  | none => simp [HolFiniteMapExact.dom, hl]
  | some v => simp [HolFiniteMapExact.dom, hl, holFapply_of_lookup hl]

open Classical in
/-- HOL `evaluate_SeqTempImm` (`word_bignumProofScript.sml:483`): the
    immediate/register variant of `evaluate_SeqTemp`, with the all-registers
    guard and the source register-or-immediate value choice. Length note: HOL
    is 12 lines from the Theorem line through QED (463-474); Lean is 39 lines
    (about 3.3x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "evaluate_SeqTempImm"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem evaluate_seqTempImm {width : Nat} [NeZero width] {C F : Type}
    (i : Nat) (ri : WordRegImm (BitVec width))
    (p : WordLangProgHOL (BitVec width)) (t : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate (seqTempImm i ri p) t =
      if (∀ r : Nat, ri = .reg r →
          (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom) then
        WordSemStateFiniteExact.evaluate p
          (WordSemStateFiniteExact.setVar i
            (match ri with
             | .imm w => .word w
             | .reg r => holFapply t.store (.temp (BitVec.ofNat 5 r))) t)
      else WordSemStateFiniteExact.evaluate (seqTempImm i ri p) t := by
  cases ri with
  | reg r =>
      simp only [seqTempImm]
      rw [evaluate_seqTemp]
      have hcond :
          (∀ r' : Nat,
            (WordRegImm.reg r : WordRegImm (BitVec width)) = WordRegImm.reg r' →
              (.temp (BitVec.ofNat 5 r')) ∈ t.store.dom) ↔
            (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom := by
        constructor
        · intro h
          exact h r rfl
        · intro h r' hr
          cases hr
          exact h
      rw [hcond]
      by_cases hdom : (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom
      · simp [hdom]
      · simp [hdom]
  | imm w =>
      simp only [seqTempImm]
      have hseq := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
        (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hasg := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
        (F := F)).2.2.2.2.2.1
      rw [hseq, hasg]
      simp [WordSemStateFiniteExact.wordExp]

/-- Original `env_to_list_insert_0_LN` (`word_bignumProofScript.sml:356`): the
environment list of the singleton tree `insert 0 ret_val LN` is
`[(0, ret_val)]` and its permutation is shifted by one. Length note: HOL is 11
lines (356-366), Lean is 20 lines (about 1.8x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml"
  "env_to_list_insert_0_LN" (words_as_type_indexed_bitvec)]
theorem wordSemEnvToList_insert_zero {width : Nat} [NeZero width]
    (retVal : WordLocW width) (p : Nat → Nat → Nat) :
    wordSemEnvToList (sptInsert 0 retVal (.ln : Spt (WordLocW width))) p =
      ([(0, retVal)], fun n => p (n + 1)) := by
  have hlist : sptToAList (sptInsert 0 retVal (.ln : Spt (WordLocW width))) =
      [(0, retVal)] := by
    simp [sptToAList, sptFoldi]
  have hsort : Basis.Pure.MlList.sort wordSemKeyValCompare [(0, retVal)] =
      [(0, retVal)] := by
    simp [Basis.Pure.MlList.sort, Basis.Pure.MlList.mergesortTail,
      Basis.Pure.MlList.mergesortNTail]
  have hrearr : wordSemListRearrange (p 0) [(0, retVal)] = [(0, retVal)] := by
    unfold wordSemListRearrange
    by_cases hbij : wordSemBijCount (p 0) [(0, retVal)].length
    · rw [dite_eq_left hbij]
      simp
    · rw [dite_eq_right hbij]
  unfold wordSemEnvToList
  simp only [hlist, hsort, hrearr]

open Classical in
/-- HOL `evaluate_SeqTempImmNot` (`word_bignumProofScript.sml:476`): the
register-immediate variant that writes the complement of the source register
or immediate. HOL's `ARB` word locations are the shared `holArb`. `holFapply`
renders `store ' key` and the guard keeps its membership and word-value form.
Length note: HOL is 14 lines (476-489). Lean is 85 lines (about 6.1x,
disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml"
  "evaluate_SeqTempImmNot"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem evaluate_seqTempImmNot {width : Nat} [NeZero width] {C F : Type}
    (i : Nat) (ri : WordRegImm (BitVec width))
    (p : WordLangProgHOL (BitVec width)) (t : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate (seqTempImmNot i ri p) t =
      if (∀ r : Nat, ri = .reg r →
          (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom ∧
            ∃ w : BitVec width,
              holFapply t.store (.temp (BitVec.ofNat 5 r)) = .word w) then
        WordSemStateFiniteExact.evaluate p
          (WordSemStateFiniteExact.setVar i
            (match ri with
             | .reg r =>
                 match holFapply t.store (.temp (BitVec.ofNat 5 r)) with
                 | .word w => .word (~~~w)
                 | .loc _ _ => holArb (WordLocW width)
             | .imm w => .word (~~~w)) t)
      else WordSemStateFiniteExact.evaluate (seqTempImmNot i ri p) t := by
  have hseq := (WordSemStateFiniteExact.evaluate_def_rebound (width := width)
    (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hasg := (WordSemStateFiniteExact.evaluate_def_rebound (width := width)
    (C := C) (F := F)).2.2.2.2.2.1
  cases ri with
  | reg r =>
      simp only [seqTempImmNot]
      conv_lhs => rw [evaluate_seqTemp]
      have hcond :
          (∀ r' : Nat,
            (WordRegImm.reg r : WordRegImm (BitVec width)) = WordRegImm.reg r' →
              (.temp (BitVec.ofNat 5 r')) ∈ t.store.dom ∧
                ∃ w : BitVec width,
                  holFapply t.store (.temp (BitVec.ofNat 5 r')) = .word w) ↔
          ((.temp (BitVec.ofNat 5 r)) ∈ t.store.dom ∧
            ∃ w : BitVec width,
              holFapply t.store (.temp (BitVec.ofNat 5 r)) = .word w) := by
        constructor
        · intro h
          exact h r rfl
        · intro h r' hr
          cases hr
          exact h
      rw [hcond]
      cases hl : t.store.lookup (.temp (BitVec.ofNat 5 r)) with
      | none =>
          have hdom : (.temp (BitVec.ofNat 5 r)) ∉ t.store.dom := by
            simp [HolFiniteMapExact.dom, hl]
          simp [hdom, hl, holFapply]
      | some v =>
          cases v with
          | word w =>
              have hdom : (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom := by
                simp [HolFiniteMapExact.dom, hl]
              have hfw : holFapply t.store (.temp (BitVec.ofNat 5 r)) = .word w :=
                holFapply_of_lookup hl
              have hguard : (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom ∧
                  ∃ w' : BitVec width,
                    holFapply t.store (.temp (BitVec.ofNat 5 r)) = .word w' :=
                ⟨hdom, w, hfw⟩
              rw [ite_eq_left hdom, ite_eq_left hguard, hfw]
              simp [hseq, hasg, WordSemStateFiniteExact.wordExp,
                WordSemStateFiniteExact.getVar, WordSemStateFiniteExact.setVar,
                sptLookup_sptInsert_same, theWords, wordOpHOL, wordOp, sptInsertShadow]
          | loc l1 l2 =>
              have hdom : (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom := by
                simp [HolFiniteMapExact.dom, hl]
              have hfw : holFapply t.store (.temp (BitVec.ofNat 5 r)) = .loc l1 l2 :=
                holFapply_of_lookup hl
              have hguard : ¬ ((.temp (BitVec.ofNat 5 r)) ∈ t.store.dom ∧
                  ∃ w : BitVec width,
                    holFapply t.store (.temp (BitVec.ofNat 5 r)) = .word w) := by
                rintro ⟨_, w, hw⟩
                rw [hfw] at hw
                cases hw
              rw [ite_eq_left hdom, ite_eq_right hguard]
              rw [evaluate_seqTemp, ite_eq_left hdom]
  | imm w =>
      simp only [seqTempImmNot]
      have hguard : (∀ r : Nat,
          (WordRegImm.imm w : WordRegImm (BitVec width)) = .reg r →
            (.temp (BitVec.ofNat 5 r)) ∈ t.store.dom ∧
              ∃ w' : BitVec width,
                holFapply t.store (.temp (BitVec.ofNat 5 r)) = .word w') := by
        intro r hr
        cases hr
      rw [ite_eq_left hguard, hseq, hasg]
      simp [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.setVar]

end Flapjack.Compiler.Backend.WordBignum
