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

theorem compilePost_mul {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (n1 n2 n3 n4 : Nat)
    (hpreE : n3 ∈ s.regs.dom ∧ n4 ∈ s.regs.dom ∧ n1 ≠ n2) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.mul n1 n2 n3 n4)
      (.inr (regWrite n1
        (some (singleMul (holFapply s.regs n3) (holFapply s.regs n4) 0).1)
        (regWrite n2
          (some (singleMul (holFapply s.regs n3) (holFapply s.regs n4) 0).2) s))) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  obtain ⟨hn3dom, hn4dom, _hn12⟩ := hpreE
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hn1lt, hn2lt, _⟩ := hsyn'
  rw [compile_mul] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  let left := holFapply s.regs n3
  let right := holFapply s.regs n4
  let lowWord := BitVec.ofNat width (left.toNat * right.toNat)
  let highWord := BitVec.ofNat width ((left.toNat * right.toNat) / 2 ^ width)
  have hlow : left * right = lowWord := by
    dsimp only [lowWord]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul]
  have hsingle : singleMul left right 0 = (lowWord, highWord) := by
    dsimp only [singleMul]
    rw [hlow]
    simp [highWord]
  let sets : WordLangProgHOL (BitVec width) :=
    .seq (.set (.temp (BitVec.ofNat 5 n2)) (.var i))
      (.set (.temp (BitVec.ofNat 5 n1)) (.var (i + 1)))
  let rest2 : WordLangProgHOL (BitVec width) :=
    .seq (.inst (.arith (.longMul i (i + 1) (i + 2) (i + 3)))) sets
  let rest1 : WordLangProgHOL (BitVec width) := seqTemp (i + 2) n3 rest2
  let prog : WordLangProgHOL (BitVec width) := seqTemp (i + 3) n4 rest1
  let tA := WordSemStateFiniteExact.setVar (i + 3) (.word right) t1
  let tB := WordSemStateFiniteExact.setVar (i + 2) (.word left) tA
  let tHigh := WordSemStateFiniteExact.setVar i (.word highWord) tB
  let tD := WordSemStateFiniteExact.setVar (i + 1) (.word lowWord) tHigh
  let tE := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n2)) (.word highWord) tD
  let t2 := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n1)) (.word lowWord) tE
  have hrelA : stateRel s tA cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame (i + 3) (.word right) hrel
  have hrelB : stateRel s tB cs2 t0 frame :=
    stateRel_setVar s tA cs2 t0 frame (i + 2) (.word left) hrelA
  have hevalT1 : WordSemStateFiniteExact.evaluate prog t1 =
      WordSemStateFiniteExact.evaluate rest1 tA := by
    dsimp only [prog]
    simpa only [tA, right] using
      evaluate_seqTemp_val s t1 cs2 t0 frame hrel (i + 3) n4 rest1 hn4dom
  have hevalT2 : WordSemStateFiniteExact.evaluate rest1 tA =
      WordSemStateFiniteExact.evaluate rest2 tB := by
    dsimp only [rest1]
    simpa only [tA, tB, left] using
      evaluate_seqTemp_val s tA cs2 t0 frame hrelA (i + 2) n3 rest2 hn3dom
  have hgetLeft : WordSemStateFiniteExact.getVar (i + 2) tB =
      some (.word left) := by
    simp [tB, WordSemStateFiniteExact.getVarSetVar]
  have hgetRight : WordSemStateFiniteExact.getVar (i + 3) tB =
      some (.word right) := by
    simp [tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hevalInst : WordSemStateFiniteExact.evaluate
      (.inst (.arith (.longMul i (i + 1) (i + 2) (i + 3)))) tB =
      (none, tD) := by
    have h := evaluate_longMul_inst i (i + 1) (i + 2) (i + 3) tB
      left right hgetLeft hgetRight
    simpa [tD, tHigh, lowWord, highWord] using h
  have hgetHigh : WordSemStateFiniteExact.getVar i tD =
      some (.word highWord) := by
    simp [tD, tHigh, WordSemStateFiniteExact.getVarSetVar]
  have hgetLow : WordSemStateFiniteExact.getVar (i + 1) tD =
      some (.word lowWord) := by
    simp [tD, WordSemStateFiniteExact.getVarSetVar]
  have hwordHigh : WordSemStateFiniteExact.wordExp tD (.var i) =
      some (.word highWord) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetHigh]
  have hguard1 : ¬ ((.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet1 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n2)) (.var i)) tD = (none, tE) := by
    rw [evaluate_set_rebound, ite_eq_right hguard1, hwordHigh]
  have hgetLowE : WordSemStateFiniteExact.getVar (i + 1) tE =
      some (.word lowWord) := by
    simpa [tE, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.getVar]
      using hgetLow
  have hwordLowE : WordSemStateFiniteExact.wordExp tE (.var (i + 1)) =
      some (.word lowWord) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetLowE]
  have hguard2 : ¬ ((.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet2 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n1)) (.var (i + 1))) tE = (none, t2) := by
    rw [evaluate_set_rebound, ite_eq_right hguard2, hwordLowE]
  have hevalSets : WordSemStateFiniteExact.evaluate sets tD = (none, t2) := by
    simp only [sets, evaluate_seq_rebound, hevalSet1, hevalSet2]
  have hevalRest2 : WordSemStateFiniteExact.evaluate rest2 tB = (none, t2) := by
    dsimp only [rest2]
    rw [evaluate_seq_rebound, hevalInst]
    exact hevalSets
  have hevalProg : WordSemStateFiniteExact.evaluate prog t1 = (none, t2) := by
    rw [hevalT1, hevalT2, hevalRest2]
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq prog p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hevalProg]
  have hrelHigh : stateRel s tHigh cs2 t0 frame :=
    stateRel_setVar s tB cs2 t0 frame i (.word highWord) hrelB
  have hrelD : stateRel s tD cs2 t0 frame :=
    stateRel_setVar s tHigh cs2 t0 frame (i + 1) (.word lowWord) hrelHigh
  have hrelMid : stateRel (regWrite n2 (some highWord) s)
      (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n2))
        (.word highWord) tD) cs2 t0 frame :=
    stateRel_regWrite_setStore s tD cs2 t0 frame n2 highWord hn2lt hrelD
  have hrelFinal : stateRel
      (regWrite n1 (some lowWord) (regWrite n2 (some highWord) s))
      (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n1))
        (.word lowWord) (WordSemStateFiniteExact.setStore
          (.temp (BitVec.ofNat 5 n2)) (.word highWord) tD)) cs2 t0 frame :=
    stateRel_regWrite_setStore (regWrite n2 (some highWord) s)
      (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n2))
        (.word highWord) tD) cs2 t0 frame n1 lowWord hn1lt hrelMid
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t2, tE, tD, tHigh, tB, tA, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]
  · have hlocals : t2.locals =
        sptInsert (i + 1) (.word lowWord)
          (sptInsert i (.word highWord)
            (sptInsert (i + 2) (.word left)
              (sptInsert (i + 3) (.word right) t1.locals))) := by
      simp [t2, tE, tD, tHigh, tB, tA, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    have h00 : (0 : Nat) ≠ i := by omega
    have h01 : (0 : Nat) ≠ i + 1 := by omega
    have h02 : (0 : Nat) ≠ i + 2 := by omega
    have h03 : (0 : Nat) ≠ i + 3 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (WordLocW.word lowWord) _ h01]
    rw [sptLookup_sptInsert_ne i 0 (WordLocW.word highWord) _ h00]
    rw [sptLookup_sptInsert_ne (i + 2) 0 (WordLocW.word left) _ h02]
    rw [sptLookup_sptInsert_ne (i + 3) 0 (WordLocW.word right) t1.locals h03]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · have hsingle' : singleMul (holFapply s.regs n3) (holFapply s.regs n4) 0 =
        (lowWord, highWord) := by
      simpa only [left, right] using hsingle
    simp only [hsingle']
    simpa [t2, tE] using hrelFinal
  · simp [t2, tE, tD, tHigh, tB, tA, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]

private theorem nodup_five_consecutive (i : Nat) :
    [i, i + 1, i + 2, i + 3, i + 4].Nodup := by
  simp [List.nodup_cons, List.mem_cons]

private theorem tempNe28 {a : Nat} (ha : a < 32) (h : a ≠ 28) :
    (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠ .temp (BitVec.ofNat 5 28) := by
  intro heq
  exact h ((temp_eq_iff ha (by omega)).mp heq)

private theorem setStore28_lookup_ne {width : Nat} [NeZero width] {C F : Type}
    (t : WordSemStateFiniteExact width C F) (w : BitVec width)
    (key : WordStoreHOL)
    (hne : key ≠ (.temp (BitVec.ofNat 5 28) : WordStoreHOL)) :
    (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 28)) (.word w) t).store.lookup
      key = t.store.lookup key := by
  unfold WordSemStateFiniteExact.setStore
  simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hne, ite_false]

theorem compilePost_div {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (n1 n2 n3 n4 n5 : Nat)
    (hpreE : n3 ∈ s.regs.dom ∧ n4 ∈ s.regs.dom ∧ n5 ∈ s.regs.dom ∧
      n1 ≠ n2 ∧ singleDivPre (holFapply s.regs n3) (holFapply s.regs n4)
        (holFapply s.regs n5)) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.div n1 n2 n3 n4 n5)
      (.inr (regWrite n1
        (some (singleDiv (holFapply s.regs n3) (holFapply s.regs n4)
          (holFapply s.regs n5)).1)
        (regWrite n2
          (some (singleDiv (holFapply s.regs n3) (holFapply s.regs n4)
            (holFapply s.regs n5)).2) s))) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  obtain ⟨hn3dom, hn4dom, hn5dom, hn12, hdivpre⟩ := hpreE
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hn1lt, hn2lt, _⟩ := hsyn'
  rw [compile_div] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  let div3 := holFapply s.regs n3
  let div4 := holFapply s.regs n4
  let div5 := holFapply s.regs n5
  let q := (singleDiv div3 div4 div5).1
  let r := (singleDiv div3 div4 div5).2
  have hsd : singleDiv div3 div4 div5 = (q, r) := by simp [q, r]
  have hrel_copy := hrel
  obtain ⟨hc, ha, hr, hcodeRel, hdivAssum, htd, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14⟩ := hrel_copy
  have hprem : 0 < i ∧ 0 < i + 1 ∧ 0 < i + 2 ∧ 0 < i + 3 ∧ 0 < i + 4 ∧
      [i, i + 1, i + 2, i + 3, i + 4].Nodup ∧ t1.code = t1.code ∧
      t1.termdep ≠ 0 ∧ WordSemStateFiniteExact.getVar 0 t1 = some retVal ∧
      singleDivPre div3 div4 div5 := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, rfl, htd, hget,
      hdivpre⟩
    exact nodup_five_consecutive i
  obtain ⟨max, hDivEval0⟩ := hdivAssum t1 n l i (i + 1) (i + 2) (i + 3) (i + 4)
    div3 div4 div5 retVal hprem
  let t3 : WordSemStateFiniteExact width C F :=
    { t1 with permute := (fun k => t1.permute (k + 1)), locals := .ln, stackMax := max }
  let tCall := WordSemStateFiniteExact.setVar 0 retVal
    (WordSemStateFiniteExact.setVar (i + 1) (.word r)
      (WordSemStateFiniteExact.setVar i (.word q)
        (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 28))
          (.word r) t3)))
  let sets : WordLangProgHOL (BitVec width) :=
    .seq (.set (.temp (BitVec.ofNat 5 n1)) (.var i))
      (.set (.temp (BitVec.ofNat 5 n2)) (.var (i + 1)))
  let dcode : WordLangProgHOL (BitVec width) :=
    divCode n l i (i + 1) (i + 2) (i + 3) (i + 4)
  let rest3 : WordLangProgHOL (BitVec width) := .seq dcode sets
  let rest2 : WordLangProgHOL (BitVec width) := seqTemp (i + 2) n3 rest3
  let rest1 : WordLangProgHOL (BitVec width) := seqTemp (i + 3) n4 rest2
  let prog : WordLangProgHOL (BitVec width) := seqTemp (i + 4) n5 rest1
  let tA := WordSemStateFiniteExact.setVar (i + 4) (.word div5) t1
  let tB := WordSemStateFiniteExact.setVar (i + 3) (.word div4) tA
  let tC := WordSemStateFiniteExact.setVar (i + 2) (.word div3) tB
  let tE := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n1)) (.word q) tCall
  let t2 := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 n2)) (.word r) tE
  have hDivEval : WordSemStateFiniteExact.evaluate dcode tC = (none, tCall) := by
    have h := hDivEval0
    simp only [hsd, dcode, tCall, tC, tB, tA, t3,
      WordSemStateFiniteExact.setVar] at h ⊢
    exact h
  have hrelA : stateRel s tA cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame (i + 4) (.word div5) hrel
  have hrelB : stateRel s tB cs2 t0 frame :=
    stateRel_setVar s tA cs2 t0 frame (i + 3) (.word div4) hrelA
  have hrelC : stateRel s tC cs2 t0 frame :=
    stateRel_setVar s tB cs2 t0 frame (i + 2) (.word div3) hrelB
  have hevalT1 : WordSemStateFiniteExact.evaluate prog t1 =
      WordSemStateFiniteExact.evaluate rest1 tA := by
    dsimp only [prog]
    simpa only [tA, div5] using
      evaluate_seqTemp_val s t1 cs2 t0 frame hrel (i + 4) n5 rest1 hn5dom
  have hevalT2 : WordSemStateFiniteExact.evaluate rest1 tA =
      WordSemStateFiniteExact.evaluate rest2 tB := by
    dsimp only [rest1]
    simpa only [tA, tB, div4] using
      evaluate_seqTemp_val s tA cs2 t0 frame hrelA (i + 3) n4 rest2 hn4dom
  have hevalT3 : WordSemStateFiniteExact.evaluate rest2 tB =
      WordSemStateFiniteExact.evaluate rest3 tC := by
    dsimp only [rest2]
    simpa only [tB, tC, div3] using
      evaluate_seqTemp_val s tB cs2 t0 frame hrelB (i + 2) n3 rest3 hn3dom
  have hgetQ : WordSemStateFiniteExact.getVar i tCall = some (.word q) := by
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ i + 1 := by omega
    simp only [WordSemStateFiniteExact.getVar, tCall, t3,
      WordSemStateFiniteExact.setVar, WordSemStateFiniteExact.setStore]
    rw [sptLookup_sptInsert_ne 0 i retVal
      (sptInsert (i + 1) (WordLocW.word r) (sptInsert i (WordLocW.word q) .ln)) hi0]
    rw [sptLookup_sptInsert_ne (i + 1) i (WordLocW.word r)
      (sptInsert i (WordLocW.word q) .ln) hi1]
    exact sptLookup_sptInsert_same i (WordLocW.word q) .ln
  have hgetR : WordSemStateFiniteExact.getVar (i + 1) tCall = some (.word r) := by
    have hi10 : i + 1 ≠ 0 := by omega
    simp only [WordSemStateFiniteExact.getVar, tCall, t3,
      WordSemStateFiniteExact.setVar, WordSemStateFiniteExact.setStore]
    rw [sptLookup_sptInsert_ne 0 (i + 1) retVal
      (sptInsert (i + 1) (WordLocW.word r) (sptInsert i (WordLocW.word q) .ln)) hi10]
    exact sptLookup_sptInsert_same (i + 1) (WordLocW.word r)
      (sptInsert i (WordLocW.word q) .ln)
  have hwordQ : WordSemStateFiniteExact.wordExp tCall (.var i) =
      some (.word q) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetQ]
  have hguard1 : ¬ ((.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n1) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet1 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n1)) (.var i)) tCall = (none, tE) := by
    rw [evaluate_set_rebound, ite_eq_right hguard1, hwordQ]
  have hgetRE : WordSemStateFiniteExact.getVar (i + 1) tE = some (.word r) := by
    simpa [tE, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.getVar]
      using hgetR
  have hwordRE : WordSemStateFiniteExact.wordExp tE (.var (i + 1)) =
      some (.word r) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetRE]
  have hguard2 : ¬ ((.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 n2) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet2 : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 n2)) (.var (i + 1))) tE = (none, t2) := by
    rw [evaluate_set_rebound, ite_eq_right hguard2, hwordRE]
  have hevalSets : WordSemStateFiniteExact.evaluate sets tCall = (none, t2) := by
    simp only [sets, evaluate_seq_rebound, hevalSet1, hevalSet2]
  have hevalRest3 : WordSemStateFiniteExact.evaluate rest3 tC = (none, t2) := by
    dsimp only [rest3]
    rw [evaluate_seq_rebound, hDivEval]
    exact hevalSets
  have hevalProg : WordSemStateFiniteExact.evaluate prog t1 = (none, t2) := by
    rw [hevalT1, hevalT2, hevalT3, hevalRest3]
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq prog p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hevalProg]
  have hcallStore : tCall.store =
      (WordSemStateFiniteExact.setStore
        (.temp (BitVec.ofNat 5 28)) (.word r) t1).store := by
    simp [tCall, t3, WordSemStateFiniteExact.setVar,
      WordSemStateFiniteExact.setStore]
  have hcallMemory : tCall.memory = t1.memory := by
    simp [tCall, t3, WordSemStateFiniteExact.setVar,
      WordSemStateFiniteExact.setStore]
  have hcallDomain : tCall.mdomain = t1.mdomain := by
    simp [tCall, t3, WordSemStateFiniteExact.setVar,
      WordSemStateFiniteExact.setStore]
  have hcallCode : tCall.code = t1.code := by
    simp [tCall, t3, WordSemStateFiniteExact.setVar,
      WordSemStateFiniteExact.setStore]
  have hcallTermdep : tCall.termdep = t1.termdep := by
    simp [tCall, t3, WordSemStateFiniteExact.setVar,
      WordSemStateFiniteExact.setStore]
  have hrelCall : stateRel s tCall cs2 t0 frame := by
    have hIn1 : tempIn1 ≠ (.temp (BitVec.ofNat 5 28) : WordStoreHOL) := by
      unfold tempIn1
      exact tempNe28 (a := 31) (by omega) (by omega)
    have hIn2 : tempIn2 ≠ (.temp (BitVec.ofNat 5 28) : WordStoreHOL) := by
      unfold tempIn2
      exact tempNe28 (a := 30) (by omega) (by omega)
    have hOut : tempOut ≠ (.temp (BitVec.ofNat 5 28) : WordStoreHOL) := by
      unfold tempOut
      exact tempNe28 (a := 29) (by omega) (by omega)
    have hlook1 : tCall.store.lookup tempIn1 = t1.store.lookup tempIn1 := by
      rw [hcallStore]
      exact setStore28_lookup_ne t1 r tempIn1 hIn1
    have hlook2 : tCall.store.lookup tempIn2 = t1.store.lookup tempIn2 := by
      rw [hcallStore]
      exact setStore28_lookup_ne t1 r tempIn2 hIn2
    have hlook3 : tCall.store.lookup tempOut = t1.store.lookup tempOut := by
      rw [hcallStore]
      exact setStore28_lookup_ne t1 r tempOut hOut
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using hc
    · simpa [hlook1, hlook2, hlook3, hcallMemory, hcallDomain] using ha
    · intro a v hv
      obtain ⟨halt, hstore⟩ := hr a v hv
      have hne : (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠
          .temp (BitVec.ofNat 5 28) := tempNe28 (by omega) (by omega)
      have hlook : tCall.store.lookup (.temp (BitVec.ofNat 5 a)) =
          t1.store.lookup (.temp (BitVec.ofNat 5 a)) := by
        rw [hcallStore]
        exact setStore28_lookup_ne t1 r _ hne
      exact ⟨halt, by simpa [hlook] using hstore⟩
    · simpa [hcallCode] using hcodeRel
    · simpa [hcallCode] using hdivAssum
    · simpa [hcallTermdep] using htd
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h1
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h2
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h3
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h4
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h5
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h6
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h7
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h8
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h9
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h10
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h11
    · simpa [tCall, t3, WordSemStateFiniteExact.setVar,
        WordSemStateFiniteExact.setStore] using h12
    · simpa [hlook3] using h13
    · intro name hname
      have hne : name ≠ (.temp (BitVec.ofNat 5 28) : WordStoreHOL) :=
        fun heq => hname (BitVec.ofNat 5 28) heq
      have hlook : tCall.store.lookup name = t1.store.lookup name := by
        rw [hcallStore]
        exact setStore28_lookup_ne t1 r name hne
      simpa [hlook] using h14 name hname
  have hrelFinal : stateRel
      (regWrite n1 (some q) (regWrite n2 (some r) s)) t2 cs2 t0 frame :=
    stateRel_regWrite2_setStore_lowCarry s tCall cs2 t0 frame n1 n2 q r
      hn1lt hn2lt hn12 hrelCall
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t2, tE, tCall, t3, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]
  · have hlocals : t2.locals =
        sptInsert 0 retVal
          (sptInsert (i + 1) (.word r) (sptInsert i (.word q) .ln)) := by
      simp [t2, tE, tCall, t3, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    exact sptLookup_sptInsert_same 0 retVal
      (sptInsert (i + 1) (.word r) (sptInsert i (.word q) .ln))
  · simpa [t2, tE, div3, div4, div5, q, r] using hrelFinal
  · simp [t2, tE, tCall, t3, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]

end Flapjack.Compiler.Backend.WordBignum
