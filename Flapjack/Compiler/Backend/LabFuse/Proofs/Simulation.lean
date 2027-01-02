module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Pairs
public import Flapjack.Compiler.Backend.LabProps.OtherCode
public import Flapjack.Compiler.Backend.LabProps.CodeSafety

@[expose] public section

/-!
# The code after the pass does what the code did

`fused_simulation`: with some more clock, for the second instruction of a pair, the old code has the
same result and the same FFI state, if the registers agree except for dead ones. The code must not
install code.
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

theorem evaluate_skip (s : LabSem.State width C F) (hclock : s.clock ≠ 0) (hf : s.failed = false)
    (h : asmFetchAux s.pc s.code = some skipLine) :
    evaluate s = evaluate (incPc (decClock s)) := by
  rw [evaluate_inst s .skip [] 0 hclock h]
  show (if s.failed then _ else _) = _
  rw [hf]
  rfl

theorem fused_simulation (hw : 9 ≤ width) {config : AsmConfigExact width} {claims : Lab → Dead}
    {code code' : LabProgHOL width} (hno : noInstall code)
    (hfused : FusedCode config claims code code') (hfound : ∀ a b, Found config claims code code' a b)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (n : Nat) :
    ∀ (t : LabSem.State width C F) (r' : Nat → WordLocW width) (dead : Dead), t.clock = n →
      t.code = code → At config claims code code' t.pc dead → SameBut dead t.regs r' →
      ∃ extra, outcome (evaluate { t with clock := t.clock + extra }) =
        outcome (evaluate (other code' compile oracle t.clock (withRegs r' t))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro t r' dead hn hcode hat hsame
  subst hn
  by_cases hclock : t.clock = 0
  · refine ⟨0, ?_⟩
    have h1 := evaluate_clock_zero { t with clock := t.clock + 0 } hclock
    have h2 := evaluate_clock_zero (other code' compile oracle t.clock (withRegs r' t)) hclock
    rw [h1, h2]
    rfl
  have hloc : ∀ a b, locToPc a b code' = locToPc a b t.code := fun a b => by
    rw [hcode]; exact (hfound a b).1
  have hpos : ∀ extra, { t with clock := t.clock + extra }.clock ≠ 0 :=
    fun extra => by simp only [ne_eq]; omega
  -- one step of both, with the clock that the rest needs
  have next : ∀ (t' : LabSem.State width C F) (r'' : Nat → WordLocW width) (dead' : Dead),
      t'.code = t.code → t'.clock = t.clock - 1 →
      At config claims code code' t'.pc dead' → SameBut dead' t'.regs r'' →
      ∃ extra, outcome (evaluate { t' with clock := t.clock + extra - 1 }) =
        outcome (evaluate (other code' compile oracle (t.clock - 1) (withRegs r'' t'))) := by
    intro t' r'' dead' hc hk hp hs
    obtain ⟨extra, h⟩ := ih (t.clock - 1) (by omega) t' r'' dead' hk (hc.trans hcode) hp hs
    refine ⟨extra, ?_⟩
    have hk' : t.clock + extra - 1 = t'.clock + extra := by omega
    rw [hk', h, hk]
  -- a jump, if the registers agree that are not dead at the target
  have jump : ∀ (target : Lab) (t1 : LabSem.State width C F), t1.code = t.code → t1.clock = t.clock →
      SameBut (claims target) t1.regs r' → withRegs r' t1 = withRegs r' { t with pc := t1.pc } →
      ∃ extra, outcome (jumpTo target { t1 with clock := t.clock + extra }) =
        outcome (jumpTo target (other code' compile oracle t.clock (withRegs r' t))) := by
    rintro ⟨a, b⟩ t1 hc1 hk1 hs heq
    have h1 : ∀ c, getPcValue (.lab a b) { t1 with clock := c } = locToPc a b t.code := fun c => by
      simp only [getPcValue, hc1]
    have h2 : getPcValue (.lab a b) (other code' compile oracle t.clock (withRegs r' t)) =
        locToPc a b t.code := hloc a b
    simp only [jumpTo, h1, h2]
    cases hpc : locToPc a b t.code with
    | none =>
      have hffi := congrArg State.ffi heq
      simp only [withRegs] at hffi
      exact ⟨0, by simp only [outcome, other, withRegs, hffi]⟩
    | some pc =>
      obtain ⟨dead', hp, hd⟩ := (hfound a b).2 pc (hcode ▸ hpc)
      obtain ⟨extra, h⟩ := next (updPc pc (decClock t1)) r' dead' hc1
        (by simp only [updPc, decClock, hk1]) hp (hs.mono hd)
      refine ⟨extra, ?_⟩
      refine Eq.trans ?_ (h.trans ?_)
      · rfl
      · have : updPc pc (decClock (other code' compile oracle t.clock (withRegs r' t))) =
            other code' compile oracle (t.clock - 1) (withRegs r' (updPc pc (decClock t1))) := by
          have h3 := congrArg (fun s => other code' compile oracle (t.clock - 1) { s with pc := pc }) heq
          exact h3.symm
        simp only [this]
  have hsame0 : SameBut (0 : Dead) t.regs r' → ∀ dead, SameBut dead t.regs r' :=
    fun h dead => h.eq ▸ SameBut.refl _ _
  have same : ∀ line, asmFetchAux t.pc t.code = some line → asmFetchAux t.pc code' = some line →
      SameBut (0 : Dead) t.regs r' → (∃ dead, At config claims code code' (t.pc + 1) dead) →
      ∃ extra, outcome (evaluate { t with clock := t.clock + extra }) =
        outcome (evaluate (other code' compile oracle t.clock (withRegs r' t))) := by
    intro line h1 h2 h0 ⟨dead1, hp1⟩
    rw [← h0.eq]
    refine step_same t code' compile oracle hclock h1 h2
      (fun w bytes len h => hno t.pc w bytes len (by rw [← hcode, h1, h])) hloc
      (by rw [hcode]; exact getLabAfter_fused hfused t.pc) ?_
    intro t' hc hk hp
    rcases hp with hp | ⟨a, b, hp⟩
    · exact next t' t'.regs dead1 hc hk (hp ▸ hp1) (SameBut.refl _ _)
    · obtain ⟨dead', hp', -⟩ := (hfound a b).2 t'.pc (hcode ▸ hp)
      exact next t' t'.regs dead' hc hk hp' (SameBut.refl _ _)
  rcases hat.view (Same := fun dead => SameBut dead t.regs r') hsame hsame0 with
    ⟨h1, h2⟩ | ⟨line, lines, hl, h1, h2, hs, hp1⟩ |
    ⟨first, second, new, lines, hp, h1, h1', h2, h2', hs, hp1⟩
  · -- no instruction
    refine ⟨0, ?_⟩
    rw [← hcode] at h1
    have g1 := evaluate_none { t with clock := t.clock + 0 } (hpos 0) h1
    have g2 := evaluate_none (other code' compile oracle t.clock (withRegs r' t)) hclock h2
    rw [g1, g2]
    rfl
  · -- the same instruction
    rw [← hcode] at h1
    have easy : lineDead claims line (linesDead claims lines) = 0 → _ :=
      fun h0 => same line h1 h2 (h0 ▸ hs) ⟨_, hp1⟩
    cases line with
    | label => simp [isLabelHOL] at hl
    | asm instruction bytes len =>
      cases instruction with
      | cbw => exact easy rfl
      | shareMem => exact easy rfl
      | asmi instruction =>
        cases instruction with
        | inst instruction =>
          have g2 := evaluate_inst (other code' compile oracle t.clock (withRegs r' t))
            instruction bytes len hclock h2
          have g1 := fun extra => evaluate_inst
            (other t.code t.compile t.compileOracle (t.clock + extra) t)
            instruction bytes len (hpos extra) h1
          simp only [asmInst_other] at g1 g2
          obtain ⟨hfail, hres⟩ := asmInst_dead instruction (linesDead claims lines) t r' hs
          cases hf : (asmInst instruction t).failed with
          | true =>
            have f1 : ∀ c f o k, (other c f o k (asmInst instruction t)).failed = true :=
              fun _ _ _ _ => hf
            have f2 : ∀ c f o k, (other c f o k (asmInst instruction (withRegs r' t))).failed = true :=
              fun _ _ _ _ => hfail.trans hf
            simp only [f1, f2, ↓reduceIte] at g1 g2
            exact ⟨0, by rw [g2]; exact (congrArg outcome (g1 0)).trans rfl⟩
          | false =>
            have f1 : ∀ c f o k, (other c f o k (asmInst instruction t)).failed = false :=
              fun _ _ _ _ => hf
            have f2 : ∀ c f o k, (other c f o k (asmInst instruction (withRegs r' t))).failed = false :=
              fun _ _ _ _ => hfail.trans hf
            simp only [f1, f2, Bool.false_eq_true, ↓reduceIte] at g1 g2
            obtain ⟨r'', he, hs'⟩ := hres hf
            have c2 := asmInstConsts instruction t
            have c3 := asmInst_frame instruction t
            obtain ⟨extra, h⟩ := next (incPc (decClock (asmInst instruction t))) r''
              (linesDead claims lines) c2.2.1 (by simp [incPc, decClock, c2.2.2.1])
              (by simpa only [incPc, decClock, c2.1] using hp1) hs'
            refine ⟨extra, ?_⟩
            rw [g2, he]
            refine (congrArg outcome (g1 extra)).trans (Eq.trans ?_ h)
            simp only [incPc, decClock, other, c2.2.1, c3]
        | _ => exact easy rfl
    | labAsm instruction w bytes len =>
      cases instruction with
      | jump target =>
        have g1 := fun extra => evaluate_jump { t with clock := t.clock + extra } target w bytes len
          (hpos extra) h1
        have g2 := evaluate_jump (other code' compile oracle t.clock (withRegs r' t))
          target w bytes len hclock h2
        rw [g2]
        simp only [g1]
        exact jump target t rfl rfl hs rfl
      | jumpCmp comparison register operand target =>
        have g1 := fun extra => evaluate_jumpCmp
          (other t.code t.compile t.compileOracle (t.clock + extra) t)
          comparison register operand target w bytes len (hpos extra) h1
        have g2 := evaluate_jumpCmp (other code' compile oracle t.clock (withRegs r' t))
          comparison register operand target w bytes len hclock h2
        have hr : ∀ c f o k (s : LabSem.State width C F),
            regImm operand (other c f o k s) = regImm operand s := by
          intro c f o k s; cases operand <;> rfl
        obtain ⟨hs1, ho⟩ := readOperand_same t hs
        obtain ⟨hs2, hreg⟩ := hs1.read
        have hreg : (other code' compile oracle t.clock (withRegs r' t)).regs register =
          t.regs register := hreg.symm
        have hreg' : ∀ extra, (other t.code t.compile t.compileOracle (t.clock + extra) t).regs register =
          t.regs register := fun _ => rfl
        rw [hr, ho, hreg] at g2
        simp only [hr, hreg'] at g1
        rw [g2]
        show ∃ extra, outcome (evaluate (other t.code t.compile t.compileOracle (t.clock + extra) t)) = _
        simp only [g1]
        cases wordSemWordCmp comparison (t.regs register) (regImm operand t) with
        | none => exact ⟨0, rfl⟩
        | some taken =>
          cases taken with
          | false => exact next (incPc (decClock t)) r' _ rfl rfl hp1 hs2.and_left
          | true => exact jump target t rfl rfl hs2.and_right rfl
      | locValue register target =>
        rcases target with ⟨a, b⟩
        have g1 := fun extra => evaluate_locValue { t with clock := t.clock + extra }
          register a b w bytes len (hpos extra) h1
        have g2 := evaluate_locValue (other code' compile oracle t.clock (withRegs r' t))
          register a b w bytes len hclock h2
        have hl : locToPc a b (other code' compile oracle t.clock (withRegs r' t)).code =
          locToPc a b t.code := hloc a b
        rw [hl] at g2
        rw [g2]
        simp only [g1]
        cases locToPc a b t.code with
        | none => exact ⟨0, rfl⟩
        | some =>
          exact next (incPc (decClock (updReg register (labToLoc (.lab a b)) t)))
            (setReg register (labToLoc (.lab a b)) r') _ rfl rfl hp1 (SameBut.write hs _)
      | _ => exact easy rfl
  · -- a pair
    rw [← hcode] at h1 h1'
    obtain ⟨c, hc⟩ : ∃ c, t.clock = c + 1 := ⟨t.clock - 1, by omega⟩
    have hpos1 : ∀ m, (other t.code t.compile t.compileOracle (m + 1) t).clock ≠ 0 :=
      fun m => Nat.succ_ne_zero m
    rcases fusePair_cases hp with
      ⟨operator, loaded, base, offset, bytes1, len1, comparison, register, operand, target, w, bytes,
        len, comparison', operands, rfl, rfl, rfl, hm, hdead, -, hok⟩ |
      ⟨loaded, value, bytes1, len1, base, offset, bytes, len, rfl, rfl, rfl, hne, hdead, -⟩
    · -- a comparison with memory
      have g1 := fun m => evaluate_inst (other t.code t.compile t.compileOracle (m + 1) t)
        (.mem operator loaded (.addr base offset)) bytes1 len1 (hpos1 m) h1
      have g2 := evaluate_jumpCmpMem (other code' compile oracle t.clock (withRegs r' t))
        comparison' operands target w bytes len hclock h2
      rw [memCompare_other] at g2
      simp only [asmInst_other] at g1
      show ∃ extra, outcome (evaluate (other t.code t.compile t.compileOracle (t.clock + extra) t)) = _
      rcases memOperands_same hw hm hok t hs with ⟨hf, hnone⟩ | ⟨value, he, hf, hcmp⟩
      · have f1 : ∀ c f o k, (other c f o k
            (asmInst (.mem operator loaded (.addr base offset)) t)).failed = true :=
          fun _ _ _ _ => hf
        simp only [f1, ↓reduceIte] at g1
        rw [hnone] at g2
        exact ⟨0, by rw [hc, Nat.add_zero, g1, ← hc, g2]; rfl⟩
      · have f1 : ∀ c f o k, (other c f o k (updReg loaded value t)).failed = false :=
          fun _ _ _ _ => hf
        simp only [he, f1, Bool.false_eq_true, ↓reduceIte] at g1
        rw [hcmp] at g2
        -- the registers that are still used agree
        have hs1 : SameBut (linesDead claims lines &&& claims target) (setReg loaded value t.regs) r' := by
          have hload : asmIsLoad operator = true := by
            unfold memOperands at hm; split at hm <;> first | rfl | simp at hm
          have hs : SameBut (((((linesDead claims lines &&& claims target).read register).readOperand
              operand).write loaded).read base) t.regs r' := by
            have hs := hs
            simp only [lineDead, instDead, hload, ↓reduceIte] at hs
            exact hs
          intro x hx
          have hxl : x ≠ loaded := fun hx' => by
            rw [hx', hdead] at hx; exact absurd hx (by simp)
          simp only [setReg, hxl, ↓reduceIte]
          refine (SameBut.read hs).1 x ?_
          cases operand <;>
            simp [Dead.write, Dead.read, Dead.readOperand, BitVec.getLsbD_twoPow, Ne.symm hxl,
              show (linesDead claims lines &&& claims target).getLsbD x = false from hx]
        let t1 : LabSem.State width C F := incPc (updReg loaded value t)
        have step1 : ∀ m, evaluate (other t.code t.compile t.compileOracle (m + 1) t) =
            evaluate { t1 with clock := m } := fun m => g1 m
        have step2 : ∀ m, m ≠ 0 → evaluate (other t.code t.compile t.compileOracle (m + 1) t) =
            match wordSemWordCmp comparison (setReg loaded value t.regs register)
              (regImm operand (updReg loaded value t)) with
            | none => (.error, { t1 with clock := m })
            | some false => evaluate (incPc (decClock { t1 with clock := m }))
            | some true => jumpTo target { t1 with clock := m } := by
          intro m hm0
          rw [step1, evaluate_jumpCmp { t1 with clock := m } comparison register operand target
            w bytes len hm0 h1']
          have hr : regImm operand { t1 with clock := m } =
              regImm operand (updReg loaded value t) := by cases operand <;> rfl
          rw [hr]
          rfl
        rw [g2]
        cases hcomp : wordSemWordCmp comparison (setReg loaded value t.regs register)
            (regImm operand (updReg loaded value t)) with
        | none => exact ⟨1, by rw [step2 t.clock hclock, hcomp]; rfl⟩
        | some taken =>
          cases taken with
          | true =>
            obtain ⟨extra, h⟩ := jump target t1 rfl rfl hs1.and_right rfl
            exact ⟨extra + 1, by rw [← Nat.add_assoc, step2 _ (by omega), hcomp]; exact h⟩
          | false =>
            -- the second position has a `Skip` in the new code
            simp only
            by_cases h1c : c = 0
            · refine ⟨0, ?_⟩
              rw [hc, Nat.add_zero, step1, evaluate_clock_zero _ h1c, evaluate_clock_zero _ h1c]
              rfl
            · rw [evaluate_skip (incPc (decClock (other code' compile oracle t.clock (withRegs r' t))))
                (by simp only [incPc, decClock, other]; omega) hf h2']
              obtain ⟨extra, h⟩ := ih (c - 1) (by omega)
                (incPc (decClock { t1 with clock := c })) r' _ rfl hcode hp1 hs1.and_left
              refine ⟨extra, ?_⟩
              rw [show t.clock + extra = c + extra + 1 by omega, step2 _ (by omega), hcomp, hc]
              refine Eq.trans ?_ h
              simp only [incPc, decClock]
              rw [show c + extra - 1 = c - 1 + extra by omega]
    · -- a constant that is stored
      let ext : AsmExt := .storeImm base offset.toInt value.toInt
      have hs : SameBut ((((linesDead claims lines).read loaded).read base).write loaded) t.regs r' := hs
      have hs0 : SameBut (linesDead claims lines) (setReg loaded (.word value) t.regs) r' := by
        intro x hx
        have hxl : x ≠ loaded := fun hx' => by rw [hx', hdead] at hx; exact absurd hx (by simp)
        simp only [setReg, hxl, ↓reduceIte]
        refine hs x ?_
        simp [Dead.write, Dead.read, BitVec.getLsbD_twoPow, Ne.symm hxl, hx]
      have hbase : t.regs base = r' base := by
        have := (SameBut.read (hs.write (.word 0))).2
        simpa only [hne, ↓reduceIte] using this
      have g1 := fun m => evaluate_inst (other t.code t.compile t.compileOracle (m + 1) t)
        (.const loaded value) bytes1 len1 (hpos1 m) h1
      have g2 := evaluate_ext (other code' compile oracle t.clock (withRegs r' t)) ext bytes len
        hclock h2
      rw [asmExt_other, (storeImm_same hne t hbase).2] at g2
      obtain ⟨k1, k2, k3, k4⟩ := asmExtConsts ext t
      obtain ⟨k5, k6⟩ := asmExt_frame ext t
      show ∃ extra, outcome (evaluate (other t.code t.compile t.compileOracle (t.clock + extra) t)) = _
      cases hf0 : t.failed with
      | true =>
        have hf : (asmExt ext t).failed = true := by
          simp only [ext, asmExt, storeValue]; split <;> simp [assertState, updMem, hf0]
        refine ⟨0, ?_⟩
        rw [hc, Nat.add_zero, g1, ← hc, g2]
        split
        · split
          · rfl
          · rename_i hn; exact absurd hf hn
        · rename_i hn; exact absurd hf0 hn
      | false =>
      let t1 : LabSem.State width C F := updReg loaded (.word value) { t with pc := t.pc + 1 }
      have step1 : ∀ m, evaluate (other t.code t.compile t.compileOracle (m + 1) t) =
          evaluate { t1 with clock := m } := by
        intro m
        rw [g1]
        have f1 : ∀ c f o k, (asmInst (.const loaded value) (other c f o k t)).failed = false :=
          fun _ _ _ _ => hf0
        simp only [f1, Bool.false_eq_true, ↓reduceIte]
        rfl
      have step2 : ∀ m, m ≠ 0 → evaluate (other t.code t.compile t.compileOracle (m + 1) t) =
          if (asmExt ext t).failed then (.error, { t1 with clock := m })
          else evaluate { withRegs (setReg loaded (.word value) t.regs) (asmExt ext t) with
            pc := t.pc + 1 + 1, clock := m - 1 } := by
        intro m hm0
        rw [step1, evaluate_inst { t1 with clock := m } (.mem .store loaded (.addr base offset))
          bytes len hm0 h1']
        have h3 := (storeImm_same (C := C) (F := F) (value := value) (offset := offset) hne
          { t with pc := t.pc + 1, clock := m } hbase).1
        have h4 := asmExt_reframe ext t (t.pc + 1) t.code t.compile t.compileOracle m
        have h5 : asmInst (.mem .store loaded (.addr base offset)) { t1 with clock := m } =
            withRegs (setReg loaded (.word value) t.regs)
              { asmExt ext t with pc := t.pc + 1, code := t.code, compile := t.compile
                                  compileOracle := t.compileOracle, clock := m } :=
          h3.trans (congrArg (withRegs _) h4)
        rw [h5]
        have f1 : (withRegs (setReg loaded (.word value) t.regs)
              { asmExt ext t with pc := t.pc + 1, code := t.code, compile := t.compile
                                  compileOracle := t.compileOracle, clock := m }).failed =
            (asmExt ext t).failed := rfl
        rw [f1]
        split
        · rfl
        · simp only [incPc, decClock, withRegs, k2, k5, k6]
      have f2 : ∀ c f o k, (other c f o k (withRegs r' (asmExt ext t))).failed =
          (asmExt ext t).failed := fun _ _ _ _ => rfl
      rw [f2] at g2
      rw [g2]
      cases hf : (asmExt ext t).failed with
      | true =>
        refine ⟨1, ?_⟩
        rw [step2 t.clock hclock, hf]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1c : c = 0
        · refine ⟨0, ?_⟩
          rw [hc, Nat.add_zero, step1, evaluate_clock_zero _ h1c, evaluate_clock_zero _ h1c]
          exact congrArg (Prod.mk MachineResult.timeOut) k4.symm
        · rw [evaluate_skip (incPc (decClock (other code' compile oracle t.clock
              (withRegs r' (asmExt ext t)))))
            (by simp only [incPc, decClock, other]; omega) hf
            (by simpa only [incPc, decClock, other, withRegs, k1] using h2')]
          obtain ⟨extra, h⟩ := ih (c - 1) (by omega)
            { withRegs (setReg loaded (.word value) t.regs) (asmExt ext t) with
              pc := t.pc + 1 + 1, clock := c - 1 } r' _ rfl (k2.trans hcode) hp1 hs0
          refine ⟨extra, ?_⟩
          rw [show t.clock + extra = c + extra + 1 by omega, step2 _ (by omega), hf, hc]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show c + extra - 1 = c - 1 + extra by omega]
          refine h.trans ?_
          simp only [incPc, decClock, other, withRegs, k1, Nat.add_sub_cancel]

end Flapjack.Compiler.Backend.LabFuse
