module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness

@[expose] public section

/-! Arithmetic cases (`Add`, `Sub`, `Mul`, `Div`) of the `compile_thm` proof
(`word_bignumProofScript.sml`), split out of `CompileCorrectness.lean`. -/

namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc
open Flapjack.Misc.Multiword
open Flapjack.SetSep
open Flapjack.Compiler.Encoders.Asm

private theorem evaluate_inst_rebound {width : Nat} [NeZero width] {C F : Type}
    (i : WordLangInst (BitVec width)) (s : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate (.inst i) s =
      match WordSemStateFiniteExact.inst i s with
      | some s1 => (none, s1)
      | none => (some .error, s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.1 s i

private theorem getVars_two {width : Nat} [NeZero width] {C F : Type}
    (a b : Nat) (va vb : WordLocW width) (t : WordSemStateFiniteExact width C F)
    (ha : WordSemStateFiniteExact.getVar a t = some va)
    (hb : WordSemStateFiniteExact.getVar b t = some vb) :
    WordSemStateFiniteExact.getVars [a, b] t = some [va, vb] := by
  simp [WordSemStateFiniteExact.getVars, ha, hb]

private theorem getVars_three {width : Nat} [NeZero width] {C F : Type}
    (a b c : Nat) (va vb vc : WordLocW width) (t : WordSemStateFiniteExact width C F)
    (ha : WordSemStateFiniteExact.getVar a t = some va)
    (hb : WordSemStateFiniteExact.getVar b t = some vb)
    (hc : WordSemStateFiniteExact.getVar c t = some vc) :
    WordSemStateFiniteExact.getVars [a, b, c] t = some [va, vb, vc] := by
  simp [WordSemStateFiniteExact.getVars, ha, hb, hc]

private theorem evaluate_addCarry_inst {width : Nat} [NeZero width] {C F : Type}
    (r1 r2 r3 r4 : Nat) (t : WordSemStateFiniteExact width C F)
    (l r c : BitVec width)
    (h2 : WordSemStateFiniteExact.getVar r2 t = some (.word l))
    (h3 : WordSemStateFiniteExact.getVar r3 t = some (.word r))
    (h4 : WordSemStateFiniteExact.getVar r4 t = some (.word c)) :
    WordSemStateFiniteExact.evaluate (.inst (.arith (.addCarry r1 r2 r3 r4))) t =
      (none, WordSemStateFiniteExact.setVar r4
        (.word (wordAddCarryHOL l r c).2)
        (WordSemStateFiniteExact.setVar r1 (.word (wordAddCarryHOL l r c).1) t)) := by
  have hgvs := getVars_three r2 r3 r4 (.word l) (.word r) (.word c) t h2 h3 h4
  rw [evaluate_inst_rebound]
  have hinst : WordSemStateFiniteExact.inst (.arith (.addCarry r1 r2 r3 r4)) t =
      some (WordSemStateFiniteExact.setVar r4
        (.word (wordAddCarryHOL l r c).2)
        (WordSemStateFiniteExact.setVar r1 (.word (wordAddCarryHOL l r c).1) t)) := by
    simp [WordSemStateFiniteExact.inst, hgvs]
  rw [hinst]

private theorem evaluate_longMul_inst {width : Nat} [NeZero width] {C F : Type}
    (r1 r2 r3 r4 : Nat) (t : WordSemStateFiniteExact width C F)
    (x y : BitVec width)
    (h3 : WordSemStateFiniteExact.getVar r3 t = some (.word x))
    (h4 : WordSemStateFiniteExact.getVar r4 t = some (.word y)) :
    WordSemStateFiniteExact.evaluate (.inst (.arith (.longMul r1 r2 r3 r4))) t =
      (none, WordSemStateFiniteExact.setVar r2
        (.word (BitVec.ofNat width (x.toNat * y.toNat)))
        (WordSemStateFiniteExact.setVar r1
          (.word (BitVec.ofNat width ((x.toNat * y.toNat) / 2 ^ width))) t)) := by
  have hgvs := getVars_two r3 r4 (.word x) (.word y) t h3 h4
  rw [evaluate_inst_rebound]
  have hinst : WordSemStateFiniteExact.inst (.arith (.longMul r1 r2 r3 r4)) t =
      some (WordSemStateFiniteExact.setVar r2
        (.word (BitVec.ofNat width (x.toNat * y.toNat)))
        (WordSemStateFiniteExact.setVar r1
          (.word (BitVec.ofNat width ((x.toNat * y.toNat) / 2 ^ width))) t)) := by
    simp [WordSemStateFiniteExact.inst, hgvs]
  rw [hinst]

private theorem evaluate_seqTemp_val {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (hrel : stateRel s t cs t0 frame)
    (i r : Nat) (p : WordLangProgHOL (BitVec width))
    (hdom : r ∈ s.regs.dom) :
    WordSemStateFiniteExact.evaluate (seqTemp i r p) t =
      WordSemStateFiniteExact.evaluate p
        (WordSemStateFiniteExact.setVar i (.word (holFapply s.regs r)) t) := by
  have hfd := stateRel_IN_FDOM s t cs t0 frame r ⟨hrel, hdom⟩
  rw [evaluate_seqTemp, ite_eq_left hfd.1, hfd.2]

private theorem evaluate_seqTempImm_val {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (hrel : stateRel s t cs t0 frame)
    (i : Nat) (ri : WordRegImm (BitVec width))
    (p : WordLangProgHOL (BitVec width))
    (hpre : evalRiPre s ri) :
    WordSemStateFiniteExact.evaluate (seqTempImm i ri p) t =
      WordSemStateFiniteExact.evaluate p
        (WordSemStateFiniteExact.setVar i (.word (evalRi s ri)) t) := by
  cases ri with
  | reg r =>
    have hdom : r ∈ s.regs.dom := by
      simpa [evalRiPre, evalExpPre] using hpre
    have hfd := stateRel_IN_FDOM s t cs t0 frame r ⟨hrel, hdom⟩
    have hguard : ∀ r' : Nat,
        (WordRegImm.reg r : WordRegImm (BitVec width)) = .reg r' →
          (.temp (BitVec.ofNat 5 r')) ∈ t.store.dom := by
      intro r' hr
      cases hr
      exact hfd.1
    rw [evaluate_seqTempImm, ite_eq_left hguard]
    dsimp only
    simp only [evalRi, evalExp]
    rw [hfd.2]
  | imm w =>
    have hguard : ∀ r' : Nat,
        (WordRegImm.imm w : WordRegImm (BitVec width)) = .reg r' →
          (.temp (BitVec.ofNat 5 r')) ∈ t.store.dom := by
      intro r' hr
      cases hr
    rw [evaluate_seqTempImm, ite_eq_left hguard]
    simp [evalRi]

private theorem evaluate_seqTempImmNot_val {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (hrel : stateRel s t cs t0 frame)
    (i : Nat) (ri : WordRegImm (BitVec width))
    (p : WordLangProgHOL (BitVec width))
    (hpre : evalRiPre s ri) :
    WordSemStateFiniteExact.evaluate (seqTempImmNot i ri p) t =
      WordSemStateFiniteExact.evaluate p
        (WordSemStateFiniteExact.setVar i (.word (~~~(evalRi s ri))) t) := by
  cases ri with
  | reg r =>
    have hdom : r ∈ s.regs.dom := by
      simpa [evalRiPre, evalExpPre] using hpre
    have hfd := stateRel_IN_FDOM s t cs t0 frame r ⟨hrel, hdom⟩
    have hguard : ∀ r' : Nat,
        (WordRegImm.reg r : WordRegImm (BitVec width)) = .reg r' →
          (.temp (BitVec.ofNat 5 r')) ∈ t.store.dom ∧
            ∃ w : BitVec width,
              holFapply t.store (.temp (BitVec.ofNat 5 r')) = .word w := by
      intro r' hr
      cases hr
      exact ⟨hfd.1, _, hfd.2⟩
    rw [evaluate_seqTempImmNot, ite_eq_left hguard]
    dsimp only
    simp only [evalRi, evalExp]
    rw [hfd.2]
  | imm w =>
    have hguard : ∀ r' : Nat,
        (WordRegImm.imm w : WordRegImm (BitVec width)) = .reg r' →
          (.temp (BitVec.ofNat 5 r')) ∈ t.store.dom ∧
            ∃ w' : BitVec width,
              holFapply t.store (.temp (BitVec.ofNat 5 r')) = .word w' := by
      intro r' hr
      cases hr
    rw [evaluate_seqTempImmNot, ite_eq_left hguard]
    simp [evalRi]

private theorem bitVec_ofNat_toNat {width : Nat} [NeZero width] (w : BitVec width) :
    BitVec.ofNat width w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem singleAddWord_eq_wordAddCarryHOL {width : Nat} [NeZero width]
    (x y c : BitVec width) :
    singleAddWord x y c = wordAddCarryHOL x y c := by
  have hzero : ∀ c : BitVec width,
      (if c == (0 : BitVec width) then (0 : Nat) else 1) =
        if c = (0 : BitVec width) then 0 else 1 := by
    intro c
    by_cases hc : c = (0 : BitVec width)
    · subst hc
      simp
    · have hbeq : (c == (0 : BitVec width)) = false := by
        rw [Bool.beq_eq_decide_eq]
        exact decide_eq_false_iff_not.mpr hc
      rw [hbeq, ite_eq_right hc]
      simp
  have hbit : ∀ c : BitVec width,
      b2n (decide (c ≠ (0 : BitVec width))) =
        if c = (0 : BitVec width) then 0 else 1 := by
    intro c
    by_cases hc : c = (0 : BitVec width)
    · subst hc
      simp [b2n]
    · have hdec : decide (c ≠ (0 : BitVec width)) = true := decide_eq_true hc
      rw [hdec, b2n, ite_eq_right hc]
  have hbitw : ∀ c : BitVec width,
      b2w (decide (c ≠ (0 : BitVec width))) =
        BitVec.ofNat width (if c = (0 : BitVec width) then 0 else 1) := by
    intro c
    rw [b2w, hbit c]
  have hover : b2w (decide (2 ^ width ≤ x.toNat + y.toNat +
        b2n (decide (c ≠ (0 : BitVec width))))) =
      (if 2 ^ width ≤ x.toNat + y.toNat +
          (if c == (0 : BitVec width) then 0 else 1)
        then (BitVec.ofNat width 1 : BitVec width)
        else BitVec.ofNat width 0) := by
    rw [hzero c, hbit c]
    by_cases h : 2 ^ width ≤ x.toNat + y.toNat +
        (if c = (0 : BitVec width) then 0 else 1)
    · have hdec : decide (2 ^ width ≤ x.toNat + y.toNat +
          (if c = (0 : BitVec width) then 0 else 1)) = true := decide_eq_true h
      rw [hdec, ite_eq_left h, b2w, b2n]
    · have hdec : decide (2 ^ width ≤ x.toNat + y.toNat +
          (if c = (0 : BitVec width) then 0 else 1)) = false :=
        decide_eq_false_iff_not.mpr h
      rw [hdec, ite_eq_right h, b2w, b2n]
  unfold singleAddWord singleAdd wordAddCarryHOL
  apply Prod.ext
  · dsimp only
    rw [hzero c, hbitw c]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_mod]
  · dsimp only
    exact hover

private theorem singleSubWord_eq_wordAddCarryHOL {width : Nat} [NeZero width]
    (x y c : BitVec width) :
    singleSubWord x y c = wordAddCarryHOL x (~~~y) c := by
  simpa [singleSubWord, singleSub, singleAddWord] using
    singleAddWord_eq_wordAddCarryHOL x (~~~y) c

private theorem regWrite_comm {width : Nat} [NeZero width]
    (n m : Nat) (w1 w2 : BitVec width) (s : MiniState width) (hne : n ≠ m) :
    regWrite n (some w1) (regWrite m (some w2) s) =
      regWrite m (some w2) (regWrite n (some w1) s) := by
  cases s with
  | mk regs arrays clock =>
    simp only [regWrite]
    congr 1
    exact updateEq_comm regs (m, w2) (n, w1) hne.symm

private theorem stateRel_regWrite2_setStore_lowCarry {width : Nat} [NeZero width]
    {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (n1 n2 : Nat) (w1 w2 : BitVec width)
    (hn1 : n1 < 25) (hn2 : n2 < 25) (hne : n1 ≠ n2)
    (hrel : stateRel s t cs t0 frame) :
    stateRel (regWrite n1 (some w1) (regWrite n2 (some w2) s))
      (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n2)) (.word w2)
        (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n1)) (.word w1) t))
      cs t0 frame := by
  have h1 := stateRel_regWrite_setStore s t cs t0 frame n1 w1 hn1 hrel
  have h2 := stateRel_regWrite_setStore (regWrite n1 (some w1) s)
    (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n1)) (.word w1) t)
    cs t0 frame n2 w2 hn2 h1
  rw [regWrite_comm n1 n2 w1 w2 s hne]
  exact h2

theorem compilePost_add {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (n1 n2 n3 : Nat) (n4 n5 : WordRegImm (BitVec width))
    (r1 r2 : BitVec width)
    (hpreE : n3 ∈ s.regs.dom ∧ evalRiPre s n4 ∧ evalRiPre s n5 ∧
      (evalRi s n5 ≠ 0 → evalRi s n5 = 1) ∧ n1 ≠ n2 ∧
      singleAddWord (holFapply s.regs n3) (evalRi s n4) (evalRi s n5) = (r1, r2)) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.add n1 n2 n3 n4 n5)
      (.inr (regWrite n1 (some r1) (regWrite n2 (some r2) s))) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  obtain ⟨hn3dom, hri4, hri5, _hcarry, hn12, hadd⟩ := hpreE
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hn1lt, hn2lt, _⟩ := hsyn'
  rw [compile_add] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  let left := holFapply s.regs n3
  let right := evalRi s n4
  let carryIn := evalRi s n5
  have hwc : wordAddCarryHOL left right carryIn = (r1, r2) := by
    rw [← singleAddWord_eq_wordAddCarryHOL left right carryIn]
    exact hadd
  let sets : WordLangProgHOL (BitVec width) :=
    .seq (.set (.temp (BitVec.ofNat 5 n1)) (.var (i + 1)))
      (.set (.temp (BitVec.ofNat 5 n2)) (.var (i + 4)))
  let rest3 : WordLangProgHOL (BitVec width) :=
    .seq (.inst (.arith (.addCarry (i + 1) (i + 2) (i + 3) (i + 4)))) sets
  let rest2 : WordLangProgHOL (BitVec width) :=
    seqTempImm (i + 3) n4 (seqTemp (i + 2) n3 rest3)
  let rest1 : WordLangProgHOL (BitVec width) := seqTempImm (i + 4) n5 rest2
  let prog : WordLangProgHOL (BitVec width) := rest1
  let tA := WordSemStateFiniteExact.setVar (i + 4) (.word carryIn) t1
  let tB := WordSemStateFiniteExact.setVar (i + 3) (.word right) tA
  let tC := WordSemStateFiniteExact.setVar (i + 2) (.word left) tB
  let tD1 := WordSemStateFiniteExact.setVar (i + 1) (.word r1) tC
  let tD := WordSemStateFiniteExact.setVar (i + 4) (.word r2) tD1
  let tE := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n1)) (.word r1) tD
  let t2 := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n2)) (.word r2) tE
  have hrelA : stateRel s tA cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame (i + 4) (.word carryIn) hrel
  have hrelB : stateRel s tB cs2 t0 frame :=
    stateRel_setVar s tA cs2 t0 frame (i + 3) (.word right) hrelA
  have hrelC : stateRel s tC cs2 t0 frame :=
    stateRel_setVar s tB cs2 t0 frame (i + 2) (.word left) hrelB
  have hevalT1 : WordSemStateFiniteExact.evaluate prog t1 =
      WordSemStateFiniteExact.evaluate rest2 tA := by
    dsimp only [prog, rest1]
    exact evaluate_seqTempImm_val s t1 cs2 t0 frame hrel (i + 4) n5 rest2 hri5
  have hevalT2 : WordSemStateFiniteExact.evaluate rest2 tA =
      WordSemStateFiniteExact.evaluate (seqTemp (i + 2) n3 rest3) tB := by
    dsimp only [rest2]
    exact evaluate_seqTempImm_val s tA cs2 t0 frame hrelA
      (i + 3) n4 (seqTemp (i + 2) n3 rest3) hri4
  have hevalT3 : WordSemStateFiniteExact.evaluate
      (seqTemp (i + 2) n3 rest3) tB =
      WordSemStateFiniteExact.evaluate rest3 tC := by
    simpa only [tC, left] using
      evaluate_seqTemp_val s tB cs2 t0 frame hrelB (i + 2) n3 rest3 hn3dom
  have hget14 : WordSemStateFiniteExact.getVar (i + 4) tC =
      some (.word carryIn) := by
    simp [tC, tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hget13 : WordSemStateFiniteExact.getVar (i + 3) tC =
      some (.word right) := by
    simp [tC, tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hget12 : WordSemStateFiniteExact.getVar (i + 2) tC =
      some (.word left) := by
    simp [tC, WordSemStateFiniteExact.getVarSetVar]
  have hevalInst : WordSemStateFiniteExact.evaluate
      (.inst (.arith (.addCarry (i + 1) (i + 2) (i + 3) (i + 4)))) tC =
      (none, tD) := by
    have h := evaluate_addCarry_inst (i + 1) (i + 2) (i + 3) (i + 4) tC
      left right carryIn hget12 hget13 hget14
    rw [hwc] at h
    simpa [tD, tD1] using h
  have hgetD1 : WordSemStateFiniteExact.getVar (i + 1) tD =
      some (.word r1) := by
    simp [tD, tD1, WordSemStateFiniteExact.getVarSetVar]
  have hgetD4 : WordSemStateFiniteExact.getVar (i + 4) tD =
      some (.word r2) := by
    simp [tD, WordSemStateFiniteExact.getVarSetVar]
  have hwordD1 : WordSemStateFiniteExact.wordExp tD (.var (i + 1)) =
      some (.word r1) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetD1]
  have hguard1 : ¬ ((.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet1 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n1)) (.var (i + 1))) tD = (none, tE) := by
    rw [evaluate_set_rebound, ite_eq_right hguard1, hwordD1]
  have hgetE4 : WordSemStateFiniteExact.getVar (i + 4) tE =
      some (.word r2) := by
    simpa [tE, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.getVar]
      using hgetD4
  have hwordE4 : WordSemStateFiniteExact.wordExp tE (.var (i + 4)) =
      some (.word r2) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetE4]
  have hguard2 : ¬ ((.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet2 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n2)) (.var (i + 4))) tE = (none, t2) := by
    rw [evaluate_set_rebound, ite_eq_right hguard2, hwordE4]
  have hevalSets : WordSemStateFiniteExact.evaluate sets tD = (none, t2) := by
    simp only [sets, evaluate_seq_rebound, hevalSet1, hevalSet2]
  have hevalRest3 : WordSemStateFiniteExact.evaluate rest3 tC = (none, t2) := by
    dsimp only [rest3]
    rw [evaluate_seq_rebound, hevalInst]
    exact hevalSets
  have hevalProg : WordSemStateFiniteExact.evaluate prog t1 = (none, t2) := by
    rw [hevalT1, hevalT2, hevalT3, hevalRest3]
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq prog p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hevalProg]
  have hrelD1 : stateRel s tD1 cs2 t0 frame :=
    stateRel_setVar s tC cs2 t0 frame (i + 1) (.word r1) hrelC
  have hrelD : stateRel s tD cs2 t0 frame :=
    stateRel_setVar s tD1 cs2 t0 frame (i + 4) (.word r2) hrelD1
  have hrelFinal : stateRel
      (regWrite n1 (some r1) (regWrite n2 (some r2) s)) t2 cs2 t0 frame :=
    stateRel_regWrite2_setStore_lowCarry s tD cs2 t0 frame n1 n2 r1 r2
      hn1lt hn2lt hn12 hrelD
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t2, tE, tD, tD1, tC, tB, tA, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]
  · have hlocals : t2.locals =
        sptInsert (i + 4) (.word r2)
          (sptInsert (i + 1) (.word r1)
            (sptInsert (i + 2) (.word left)
              (sptInsert (i + 3) (.word right)
                (sptInsert (i + 4) (.word carryIn) t1.locals)))) := by
      simp [t2, tE, tD, tD1, tC, tB, tA, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    have h01 : (0 : Nat) ≠ i + 1 := by omega
    have h02 : (0 : Nat) ≠ i + 2 := by omega
    have h03 : (0 : Nat) ≠ i + 3 := by omega
    have h04 : (0 : Nat) ≠ i + 4 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 4) 0 (WordLocW.word r2) _ h04]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (WordLocW.word r1) _ h01]
    rw [sptLookup_sptInsert_ne (i + 2) 0 (WordLocW.word left) _ h02]
    rw [sptLookup_sptInsert_ne (i + 3) 0 (WordLocW.word right) _ h03]
    rw [sptLookup_sptInsert_ne (i + 4) 0 (WordLocW.word carryIn) t1.locals h04]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · simpa [t2] using hrelFinal
  · simp [t2, tE, tD, tD1, tC, tB, tA, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]

theorem compilePost_sub {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (n1 n2 n3 : Nat) (n4 n5 : WordRegImm (BitVec width))
    (r1 r2 : BitVec width)
    (hpreE : n3 ∈ s.regs.dom ∧ evalRiPre s n4 ∧ evalRiPre s n5 ∧
      (evalRi s n5 ≠ 0 → evalRi s n5 = 1) ∧ n1 ≠ n2 ∧
      singleSubWord (holFapply s.regs n3) (evalRi s n4) (evalRi s n5) = (r1, r2)) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.sub n1 n2 n3 n4 n5)
      (.inr (regWrite n1 (some r1) (regWrite n2 (some r2) s))) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  obtain ⟨hn3dom, hri4, hri5, _hcarry, hn12, hsubwd⟩ := hpreE
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hn1lt, hn2lt, _⟩ := hsyn'
  rw [compile_sub] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  let left := holFapply s.regs n3
  let right := ~~~(evalRi s n4)
  let carryIn := evalRi s n5
  have hwc : wordAddCarryHOL left right carryIn = (r1, r2) := by
    rw [← singleSubWord_eq_wordAddCarryHOL (holFapply s.regs n3)
      (evalRi s n4) (evalRi s n5)]
    exact hsubwd
  let sets : WordLangProgHOL (BitVec width) :=
    .seq (.set (.temp (BitVec.ofNat 5 n1)) (.var (i + 1)))
      (.set (.temp (BitVec.ofNat 5 n2)) (.var (i + 4)))
  let rest3 : WordLangProgHOL (BitVec width) :=
    .seq (.inst (.arith (.addCarry (i + 1) (i + 2) (i + 3) (i + 4)))) sets
  let rest2 : WordLangProgHOL (BitVec width) :=
    seqTempImmNot (i + 3) n4 (seqTemp (i + 2) n3 rest3)
  let rest1 : WordLangProgHOL (BitVec width) := seqTempImm (i + 4) n5 rest2
  let prog : WordLangProgHOL (BitVec width) := rest1
  let tA := WordSemStateFiniteExact.setVar (i + 4) (.word carryIn) t1
  let tB := WordSemStateFiniteExact.setVar (i + 3) (.word right) tA
  let tC := WordSemStateFiniteExact.setVar (i + 2) (.word left) tB
  let tD1 := WordSemStateFiniteExact.setVar (i + 1) (.word r1) tC
  let tD := WordSemStateFiniteExact.setVar (i + 4) (.word r2) tD1
  let tE := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n1)) (.word r1) tD
  let t2 := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n2)) (.word r2) tE
  have hrelA : stateRel s tA cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame (i + 4) (.word carryIn) hrel
  have hrelB : stateRel s tB cs2 t0 frame :=
    stateRel_setVar s tA cs2 t0 frame (i + 3) (.word right) hrelA
  have hrelC : stateRel s tC cs2 t0 frame :=
    stateRel_setVar s tB cs2 t0 frame (i + 2) (.word left) hrelB
  have hevalT1 : WordSemStateFiniteExact.evaluate prog t1 =
      WordSemStateFiniteExact.evaluate rest2 tA := by
    dsimp only [prog, rest1]
    exact evaluate_seqTempImm_val s t1 cs2 t0 frame hrel (i + 4) n5 rest2 hri5
  have hevalT2 : WordSemStateFiniteExact.evaluate rest2 tA =
      WordSemStateFiniteExact.evaluate (seqTemp (i + 2) n3 rest3) tB := by
    dsimp only [rest2]
    simpa only [tB, right] using
      evaluate_seqTempImmNot_val s tA cs2 t0 frame hrelA
        (i + 3) n4 (seqTemp (i + 2) n3 rest3) hri4
  have hevalT3 : WordSemStateFiniteExact.evaluate
      (seqTemp (i + 2) n3 rest3) tB =
      WordSemStateFiniteExact.evaluate rest3 tC := by
    simpa only [tC, left] using
      evaluate_seqTemp_val s tB cs2 t0 frame hrelB (i + 2) n3 rest3 hn3dom
  have hget14 : WordSemStateFiniteExact.getVar (i + 4) tC =
      some (.word carryIn) := by
    simp [tC, tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hget13 : WordSemStateFiniteExact.getVar (i + 3) tC =
      some (.word right) := by
    simp [tC, tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hget12 : WordSemStateFiniteExact.getVar (i + 2) tC =
      some (.word left) := by
    simp [tC, WordSemStateFiniteExact.getVarSetVar]
  have hevalInst : WordSemStateFiniteExact.evaluate
      (.inst (.arith (.addCarry (i + 1) (i + 2) (i + 3) (i + 4)))) tC =
      (none, tD) := by
    have h := evaluate_addCarry_inst (i + 1) (i + 2) (i + 3) (i + 4) tC
      left right carryIn hget12 hget13 hget14
    rw [hwc] at h
    simpa [tD, tD1] using h
  have hgetD1 : WordSemStateFiniteExact.getVar (i + 1) tD =
      some (.word r1) := by
    simp [tD, tD1, WordSemStateFiniteExact.getVarSetVar]
  have hgetD4 : WordSemStateFiniteExact.getVar (i + 4) tD =
      some (.word r2) := by
    simp [tD, WordSemStateFiniteExact.getVarSetVar]
  have hwordD1 : WordSemStateFiniteExact.wordExp tD (.var (i + 1)) =
      some (.word r1) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetD1]
  have hguard1 : ¬ ((.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet1 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n1)) (.var (i + 1))) tD = (none, tE) := by
    rw [evaluate_set_rebound, ite_eq_right hguard1, hwordD1]
  have hgetE4 : WordSemStateFiniteExact.getVar (i + 4) tE =
      some (.word r2) := by
    simpa [tE, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.getVar]
      using hgetD4
  have hwordE4 : WordSemStateFiniteExact.wordExp tE (.var (i + 4)) =
      some (.word r2) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetE4]
  have hguard2 : ¬ ((.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet2 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n2)) (.var (i + 4))) tE = (none, t2) := by
    rw [evaluate_set_rebound, ite_eq_right hguard2, hwordE4]
  have hevalSets : WordSemStateFiniteExact.evaluate sets tD = (none, t2) := by
    simp only [sets, evaluate_seq_rebound, hevalSet1, hevalSet2]
  have hevalRest3 : WordSemStateFiniteExact.evaluate rest3 tC = (none, t2) := by
    dsimp only [rest3]
    rw [evaluate_seq_rebound, hevalInst]
    exact hevalSets
  have hevalProg : WordSemStateFiniteExact.evaluate prog t1 = (none, t2) := by
    rw [hevalT1, hevalT2, hevalT3, hevalRest3]
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq prog p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hevalProg]
  have hrelD1 : stateRel s tD1 cs2 t0 frame :=
    stateRel_setVar s tC cs2 t0 frame (i + 1) (.word r1) hrelC
  have hrelD : stateRel s tD cs2 t0 frame :=
    stateRel_setVar s tD1 cs2 t0 frame (i + 4) (.word r2) hrelD1
  have hrelFinal : stateRel
      (regWrite n1 (some r1) (regWrite n2 (some r2) s)) t2 cs2 t0 frame :=
    stateRel_regWrite2_setStore_lowCarry s tD cs2 t0 frame n1 n2 r1 r2
      hn1lt hn2lt hn12 hrelD
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t2, tE, tD, tD1, tC, tB, tA, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]
  · have hlocals : t2.locals =
        sptInsert (i + 4) (.word r2)
          (sptInsert (i + 1) (.word r1)
            (sptInsert (i + 2) (.word left)
              (sptInsert (i + 3) (.word right)
                (sptInsert (i + 4) (.word carryIn) t1.locals)))) := by
      simp [t2, tE, tD, tD1, tC, tB, tA, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    have h01 : (0 : Nat) ≠ i + 1 := by omega
    have h02 : (0 : Nat) ≠ i + 2 := by omega
    have h03 : (0 : Nat) ≠ i + 3 := by omega
    have h04 : (0 : Nat) ≠ i + 4 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 4) 0 (WordLocW.word r2) _ h04]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (WordLocW.word r1) _ h01]
    rw [sptLookup_sptInsert_ne (i + 2) 0 (WordLocW.word left) _ h02]
    rw [sptLookup_sptInsert_ne (i + 3) 0 (WordLocW.word right) _ h03]
    rw [sptLookup_sptInsert_ne (i + 4) 0 (WordLocW.word carryIn) t1.locals h04]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · simpa [t2] using hrelFinal
  · simp [t2, tE, tD, tD1, tC, tB, tA, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]

end Flapjack.Compiler.Backend.WordBignum
