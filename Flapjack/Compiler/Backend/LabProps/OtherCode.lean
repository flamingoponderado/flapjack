module

public import Flapjack.Compiler.Backend.LabProps.CodeAddresses
public import Flapjack.Compiler.Backend.LabProps.CodeSafety
public import Flapjack.Compiler.Backend.LabProps.SemanticsOfClock
public import Flapjack.Compiler.Backend.LabSem.Evaluate

@[expose] public section

/-!
# One step of labLang code, and of other code in the same place

Passes that change lines of `labLang` code and keep the rest use these: `other` is the same state with
other code, and `step_same` is one step of both where they have the same line.
-/

namespace Flapjack.Compiler.Backend.LabProps

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

section Frame

variable {width : Nat} [NeZero width] {C F : Type}

/-- The same state with other code, other installation data and another clock. -/
def other (code : LabProgHOL width) (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    LabSem.State width C F :=
  { s with code := code, compile := compile, compileOracle := oracle, clock := clock }

theorem asmInst_other (instruction : HolInst width) (code : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    asmInst instruction (other code compile oracle clock s) =
      other code compile oracle clock (asmInst instruction s) := by
  cases instruction with
  | skip => rfl
  | const => rfl
  | arith operation =>
    cases operation <;> simp only [asmInst, arithUpd, other, regImm]
    all_goals repeat' first
      | rfl
      | simp_all [binopUpd, updReg, assertState]
      | split
  | mem operator register address =>
    cases operator <;> simp only [asmInst, memOp, memLoad, memStore,
      memLoad32, memStore32, memLoadByte, memStoreByte, memLoadU, other, addrValue]
    all_goals repeat' first
      | rfl
      | simp_all [updReg, updMem, assertState]
      | split
  | fp operation =>
    cases operation <;> simp only [asmInst, fpUpd, other, readFpReg]
    all_goals repeat' first
      | rfl
      | simp_all [updFpReg, updReg, assertState]
      | split

theorem shareMemOp_other (operator : HolMemop) (register : Nat) (address : HolAddr width)
    (code : LabProgHOL width) (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    shareMemOp operator register address (other code compile oracle clock s) =
      (shareMemOp operator register address s).map fun
        | (.ret ffi bytes, next) => (.ret ffi bytes, other code compile oracle (clock - 1) next)
        | (.final outcome, next) => (.final outcome, other code compile oracle clock next) := by
  cases operator <;> simp only [shareMemOp, shareMemLoad, shareMemStore, other, addrValue]
  all_goals repeat' first
    | simp_all [incPc, decClock]
    | split

end Frame

section Step

variable {width : Nat} [NeZero width] {C F : Type}

/-- What the semantics sees of a run. -/
def outcome (r : MachineResult × LabSem.State width C F) : MachineResult × HolFfiState F :=
  (r.1, r.2.ffi)

/-- What a `Jump` to `target` does. -/
noncomputable def jumpTo (target : Lab) (s : LabSem.State width C F) :
    MachineResult × LabSem.State width C F :=
  match getPcValue target s with
  | none => (.error, s)
  | some pc => evaluate (updPc pc (decClock s))

theorem evaluate_jump (s : LabSem.State width C F) (target : Lab) (w : BitVec width)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.labAsm (.jump target) w bytes len)) :
    evaluate s = jumpTo target s := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h, jumpTo]
  cases getPcValue target s <;> rfl

theorem evaluate_jumpCmp (s : LabSem.State width C F) (comparison : HolCmp) (register : Nat)
    (operand : HolRegImm width) (target : Lab) (w : BitVec width) (bytes : List (BitVec 8))
    (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code =
      some (.labAsm (.jumpCmp comparison register operand target) w bytes len)) :
    evaluate s = match wordSemWordCmp comparison (s.regs register) (regImm operand s) with
      | none => (.error, s)
      | some false => evaluate (incPc (decClock s))
      | some true => jumpTo target s := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h, jumpTo]
  cases wordSemWordCmp comparison (s.regs register) (regImm operand s) with
  | none => rfl
  | some taken => cases taken <;> cases getPcValue target s <;> rfl

theorem evaluate_inst (s : LabSem.State width C F) (instruction : HolInst width)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.asm (.asmi (.inst instruction)) bytes len)) :
    evaluate s = if (asmInst instruction s).failed then (.error, s)
      else evaluate (incPc (decClock (asmInst instruction s))) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]

theorem evaluate_shareMem (s : LabSem.State width C F) (operator : HolMemop) (register : Nat)
    (address : HolAddr width) (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.asm (.shareMem operator register address) bytes len)) :
    evaluate s = match shareMemOp operator register address s with
      | none => (.error, s)
      | some (.final outcome, next) => (.halt (.ffiOutcome outcome), next)
      | some (.ret _ _, next) => evaluate { next with
          ioRegs := holShiftSeq 1 next.ioRegs
          ioFpRegs := holShiftSeq 1 next.ioFpRegs } := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]
  split <;> simp_all

theorem evaluate_locValue (s : LabSem.State width C F) (register a b : Nat) (w : BitVec width)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.labAsm (.locValue register (.lab a b)) w bytes len)) :
    evaluate s = match locToPc a b s.code with
      | none => (.error, s)
      | some _ => evaluate (incPc (decClock (updReg register (labToLoc (.lab a b)) s))) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]
  have hg : getPcValue (.lab a b) s = locToPc a b s.code := rfl
  by_cases hl : getPcValue (.lab a b) s = none
  · rw [ite_eq_left hl, ← hg, hl]
  · obtain ⟨pc, hpc⟩ := Option.ne_none_iff_exists'.mp hl
    rw [ite_eq_right hl, ← hg, hpc]

theorem evaluate_jumpReg (s : LabSem.State width C F) (register : Nat) (bytes : List (BitVec 8))
    (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.asm (.asmi (.jumpReg register)) bytes len)) :
    evaluate s = match s.regs register with
      | .loc a b => jumpTo (.lab a b) s
      | .word _ => (.error, s) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h, jumpTo, getPcValue]
  cases s.regs register with
  | word => rfl
  | loc a b => dsimp only; cases locToPc a b s.code <;> rfl

theorem evaluate_halt (s : LabSem.State width C F) (w : BitVec width) (bytes : List (BitVec 8))
    (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.labAsm .halt w bytes len)) :
    evaluate s = match s.regs s.ptrReg with
      | .word value => (.halt (if value = 0 then .success else .resourceLimitHit), s)
      | .loc _ _ => (.error, s) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]
  cases s.regs s.ptrReg with
  | loc => rfl
  | word value => dsimp only; split <;> rfl

theorem evaluate_none (s : LabSem.State width C F) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = none) : evaluate s = (.error, s) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]

theorem evaluate_clock_zero (s : LabSem.State width C F) (hclock : s.clock = 0) :
    evaluate s = (.timeOut, s) := by
  rw [evaluate, ite_eq_left hclock]

theorem asmInst_frame (instruction : HolInst width) (s : LabSem.State width C F) :
    (asmInst instruction s).compile = s.compile ∧
      (asmInst instruction s).compileOracle = s.compileOracle := by
  have h := asmInst_other instruction s.code s.compile s.compileOracle s.clock s
  have h1 := congrArg State.compile h
  have h2 := congrArg State.compileOracle h
  exact ⟨h1, h2⟩

theorem shareMemOp_frame (operator : HolMemop) (register : Nat) (address : HolAddr width)
    (s s' : LabSem.State width C F) (result : HolFfiResult F)
    (h : shareMemOp operator register address s = some (result, s')) :
    s'.code = s.code ∧ s'.compile = s.compile ∧ s'.compileOracle = s.compileOracle := by
  have h1 := shareMemOp_other operator register address s.code s.compile s.compileOracle s.clock s
  have h2 : other s.code s.compile s.compileOracle s.clock s = s := rfl
  rw [h2, h] at h1
  cases result <;> simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  all_goals
    have h3 := congrArg State.code h1.2
    have h4 := congrArg State.compile h1.2
    have h5 := congrArg State.compileOracle h1.2
    exact ⟨h3, h4, h5⟩

theorem shareMemOp_ret_pc (operator : HolMemop) (register : Nat) (address : HolAddr width)
    (s s' : LabSem.State width C F) (ffi : HolFfiState F) (bytes : List (BitVec 8))
    (h : shareMemOp operator register address s = some (.ret ffi bytes, s')) :
    s'.pc = s.pc + 1 := by
  cases operator <;> simp only [shareMemOp, shareMemLoad, shareMemStore] at h
  all_goals repeat' first
    | (simp_all [incPc, decClock]; done)
    | split at h
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    try rfl

/-! The instructions with an operand in memory. -/

theorem asmExt_other (instruction : AsmExt) (code : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    asmExt instruction (other code compile oracle clock s) =
      other code compile oracle clock (asmExt instruction s) := by
  cases instruction with
  | storeImm =>
    simp only [asmExt, storeValue, other, addrValue]
    repeat' first
      | rfl
      | split
  | address operation address =>
    simp only [asmExt, asmAddress]
    have h : displacement address (other code compile oracle clock s) = displacement address s := rfl
    rw [h]
    cases displacement address s with
    | none => rfl
    | some value => exact asmInst_other _ code compile oracle clock s

theorem asmExt_frame (instruction : AsmExt) (s : LabSem.State width C F) :
    (asmExt instruction s).compile = s.compile ∧
      (asmExt instruction s).compileOracle = s.compileOracle := by
  cases instruction with
  | storeImm =>
    simp only [asmExt, storeValue]
    split <;> exact ⟨rfl, rfl⟩
  | address operation address =>
    simp only [asmExt, asmAddress]
    split
    · exact asmInst_frame _ s
    · exact ⟨rfl, rfl⟩

theorem memCompare_other (comparison : HolCmp) (operands : MemCompare) (code : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    memCompare comparison operands (other code compile oracle clock s) =
      memCompare comparison operands s := by
  cases operands <;> simp only [memCompare, loadValue, asmInst_other] <;> rfl

theorem evaluate_ext (s : LabSem.State width C F) (instruction : AsmExt)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.asm (.asmi (.ext instruction)) bytes len)) :
    evaluate s = if (asmExt instruction s).failed then (.error, s)
      else evaluate (incPc (decClock (asmExt instruction s))) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]

theorem evaluate_jumpCmpMem (s : LabSem.State width C F) (comparison : HolCmp)
    (operands : MemCompare) (target : Lab) (w : BitVec width) (bytes : List (BitVec 8))
    (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code =
      some (.labAsm (.jumpCmpMem comparison operands target) w bytes len)) :
    evaluate s = match memCompare comparison operands s with
      | none => (.error, s)
      | some false => evaluate (incPc (decClock s))
      | some true => jumpTo target s := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h, jumpTo]
  cases memCompare comparison operands s with
  | none => rfl
  | some taken => cases taken <;> cases getPcValue target s <;> rfl

/-- Unfold one step on both sides of `step_same`. -/
local macro "unfold_both" : tactic => `(tactic| (
  conv => enter [1, extra, 2]; rw [evaluate]
  conv => enter [1, extra, 1]; rw [evaluate]
  simp only [asmFetch, other, Nat.add_eq_zero_iff, $(Lean.mkIdent `hclock):ident,
    $(Lean.mkIdent `hat'):ident, $(Lean.mkIdent `hat):ident, false_and, ↓reduceIte]))

/-- One step of `t` and of the same state with the code `code'`, if both have the same line there.
`next` is the claim for the states after the step; it gets what the step keeps and the position,
which is the next line or a label. The claim is for any reflexive relation `R` of the outcomes. -/
theorem step_related {R : MachineResult × HolFfiState F → MachineResult × HolFfiState F → Prop}
    (hR : ∀ a, R a a) (t : LabSem.State width C F) (code' : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (hclock : t.clock ≠ 0) {line : LabLineHOL width}
    (hat : asmFetchAux t.pc t.code = some line) (hat' : asmFetchAux t.pc code' = some line)
    (hno : ∀ w bytes len, line ≠ .labAsm .install w bytes len)
    (hloc : ∀ a b, locToPc a b code' = locToPc a b t.code)
    (hret : getLabAfter (resultWidth := width) t.pc code' = getLabAfter t.pc t.code)
    (next : ∀ t' : LabSem.State width C F, Follows t t' →
      (t'.pc = t.pc + 1 ∨ ∃ a b, locToPc a b t.code = some t'.pc) →
      ∃ extra, R (outcome (evaluate { t' with clock := t.clock + extra - 1 }))
        (outcome (evaluate (other code' compile oracle (t.clock - 1) t')))) :
    ∃ extra, R (outcome (evaluate { t with clock := t.clock + extra }))
      (outcome (evaluate (other code' compile oracle t.clock t))) := by
  have hEq : ∀ {a b}, a = b → R a b := fun h => h ▸ hR _
  have hLeft : ∀ {a b c}, a = b → R b c → R a c := fun h h' => h ▸ h'
  have hpos : ∀ extra, { t with clock := t.clock + extra }.clock ≠ 0 :=
    fun extra => by simp only [ne_eq]; omega
  have jump : ∀ target : Lab, ∃ extra,
      R (outcome (jumpTo target { t with clock := t.clock + extra }))
        (outcome (jumpTo target (other code' compile oracle t.clock t))) := by
    rintro ⟨a, b⟩
    simp only [jumpTo, getPcValue, other, hloc]
    cases hpc : locToPc a b t.code with
    | none => exact ⟨0, hR _⟩
    | some pc =>
      exact next (updPc pc (decClock t)) (.same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl)
        (.inr ⟨a, b, hpc⟩)
  cases line with
  | label => unfold_both; exact ⟨0, hR _⟩
  | asm instruction bytes len =>
    cases instruction with
    | asmi instruction =>
      cases instruction with
      | inst instruction =>
        have hs := evaluate_inst (other code' compile oracle t.clock t)
          instruction bytes len hclock hat'
        have ht := fun extra => evaluate_inst
          (other t.code t.compile t.compileOracle (t.clock + extra) t)
          instruction bytes len (hpos extra) hat
        simp only [asmInst_other] at hs ht
        cases hfail : (asmInst instruction t).failed with
        | true =>
          have hf : ∀ c f o k, (other c f o k (asmInst instruction t)).failed = true :=
            fun _ _ _ _ => hfail
          simp only [hf, ↓reduceIte] at hs ht
          exact ⟨0, hEq (by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl)⟩
        | false =>
          have hf : ∀ c f o k, (other c f o k (asmInst instruction t)).failed = false :=
            fun _ _ _ _ => hfail
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs ht
          have h2 := asmInstConsts instruction t
          have h3 := asmInst_frame instruction t
          have h4 : incPc (decClock (asmInst instruction t)) = { asmInst instruction t with
              pc := (asmInst instruction t).pc + 1, clock := t.clock - 1 } := by
            simp only [incPc, decClock, h2.2.2.1]
          obtain ⟨extra, h⟩ := next (incPc (decClock (asmInst instruction t)))
            (h4 ▸ .inst instruction t _ hfail) (.inl (by simp [incPc, decClock, h2.1]))
          refine ⟨extra, ?_⟩
          rw [hs]
          refine hLeft ((congrArg outcome (ht extra)).trans ?_) h
          simp only [incPc, decClock, other, h2.2.1, h3]
      | jumpReg register =>
        unfold_both
        cases t.regs register with
        | word => exact ⟨0, hR _⟩
        | loc a b =>
          simp only [hloc]
          cases hpc : locToPc a b t.code with
          | none => exact ⟨0, hR _⟩
          | some pc =>
            exact next (updPc pc (decClock t)) (.same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl)
              (.inr ⟨a, b, hpc⟩)
      | ext instruction =>
        have hs := evaluate_ext (other code' compile oracle t.clock t) instruction bytes len
          hclock hat'
        have ht := fun extra => evaluate_ext
          (other t.code t.compile t.compileOracle (t.clock + extra) t)
          instruction bytes len (hpos extra) hat
        simp only [asmExt_other] at hs ht
        have h2 := asmExtConsts instruction t
        cases hfail : (asmExt instruction t).failed with
        | true =>
          have hf : ∀ c f o k, (other c f o k (asmExt instruction t)).failed = true :=
            fun _ _ _ _ => hfail
          simp only [hf, ↓reduceIte] at hs ht
          exact ⟨0, hEq (by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl)⟩
        | false =>
          have hf : ∀ c f o k, (other c f o k (asmExt instruction t)).failed = false :=
            fun _ _ _ _ => hfail
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs ht
          have h3 := asmExt_frame instruction t
          have h4 : incPc (decClock (asmExt instruction t)) = { asmExt instruction t with
              pc := (asmExt instruction t).pc + 1, clock := t.clock - 1 } := by
            simp only [incPc, decClock, h2.2.2.1]
          obtain ⟨extra, h⟩ := next (incPc (decClock (asmExt instruction t)))
            (h4 ▸ .ext instruction t _ hfail) (.inl (by simp [incPc, decClock, h2.1]))
          refine ⟨extra, ?_⟩
          rw [hs]
          refine hLeft ((congrArg outcome (ht extra)).trans ?_) h
          simp only [incPc, decClock, other, h2.2.1, h3]
      | _ => unfold_both; exact ⟨0, hR _⟩
    | cbw r1 r2 =>
      unfold_both
      cases t.regs r1 with
      | loc => exact ⟨0, hR _⟩
      | word address =>
        cases t.regs r2 with
        | loc => exact ⟨0, hR _⟩
        | word value =>
          simp only
          cases wordSemBufferWrite t.codeBuffer address (value.setWidth 8) with
          | none => exact ⟨0, hR _⟩
          | some buffer =>
            exact next (incPc (decClock { t with codeBuffer := buffer }))
              (.same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) (.inl rfl)
    | shareMem operator register address =>
      have hs := evaluate_shareMem (other code' compile oracle t.clock t)
        operator register address bytes len hclock hat'
      have ht := fun extra => evaluate_shareMem
        (other t.code t.compile t.compileOracle (t.clock + extra) t)
        operator register address bytes len (hpos extra) hat
      simp only [shareMemOp_other] at hs ht
      cases hm : shareMemOp operator register address t with
      | none =>
        simp only [hm, Option.map_none] at hs ht
        exact ⟨0, hEq (by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl)⟩
      | some result =>
        rcases result with ⟨result, t'⟩
        cases result with
        | final =>
          simp only [hm, Option.map_some] at hs ht
          exact ⟨0, hEq (by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl)⟩
        | ret ffi returned =>
          simp only [hm, Option.map_some] at hs ht
          obtain ⟨h1, h2, h3⟩ := shareMemOp_frame operator register address t t' _ hm
          obtain ⟨extra, h⟩ := next { t' with
            ioRegs := holShiftSeq 1 t'.ioRegs
            ioFpRegs := holShiftSeq 1 t'.ioFpRegs }
            ⟨h1, shareMemOp_ret_clock operator register address t t' ffi returned hm,
              by obtain ⟨g1, g2, g3, g4, g5⟩ := shareMemOp_names hm; exact ⟨g1, g2, g3, g4, g5⟩,
              fun _ _ hl => (shareMemOp_labels hm hl).congr rfl rfl⟩
            (.inl (shareMemOp_ret_pc operator register address t t' ffi returned hm))
          refine ⟨extra, ?_⟩
          rw [hs]
          refine hLeft ((congrArg outcome (ht extra)).trans ?_) h
          simp only [other, h1, h2, h3]
  | labAsm instruction w bytes len =>
    cases instruction with
    | install => exact absurd rfl (hno _ _ _)
    | halt =>
      unfold_both
      cases t.regs t.ptrReg with
      | loc => exact ⟨0, hR _⟩
      | word value => exact ⟨0, by simp only; split <;> exact hR _⟩
    | jump target =>
      obtain ⟨extra, h⟩ := jump target
      have ht := evaluate_jump { t with clock := t.clock + extra } target w bytes len
        (hpos extra) hat
      have hs := evaluate_jump (other code' compile oracle t.clock t)
        target w bytes len hclock hat'
      exact ⟨extra, by rw [ht, hs]; exact h⟩
    | jumpCmp comparison register operand target =>
      have hs := evaluate_jumpCmp (other code' compile oracle t.clock t)
        comparison register operand target w bytes len hclock hat'
      have ht := fun extra => evaluate_jumpCmp { t with clock := t.clock + extra }
        comparison register operand target w bytes len (hpos extra) hat
      have hr : ∀ s' : LabSem.State width C F, s'.regs = t.regs →
          regImm operand s' = regImm operand t := by
        intro s' h; cases operand <;> simp only [regImm, h]
      rw [hr (other code' compile oracle t.clock t) rfl] at hs
      simp only [fun extra => hr { t with clock := t.clock + extra } rfl] at ht
      rw [hs]
      simp only [ht]
      show ∃ extra, R _ (outcome (match wordSemWordCmp comparison (t.regs register)
        (regImm operand t) with | none => _ | some false => _ | some true => _))
      cases wordSemWordCmp comparison (t.regs register) (regImm operand t) with
      | none => exact ⟨0, hR _⟩
      | some taken =>
        cases taken with
        | false =>
          exact next (incPc (decClock t)) (.same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) (.inl rfl)
        | true => exact jump target
    | jumpCmpMem comparison operands target =>
      have hs := evaluate_jumpCmpMem (other code' compile oracle t.clock t)
        comparison operands target w bytes len hclock hat'
      have ht := fun extra => evaluate_jumpCmpMem
        (other t.code t.compile t.compileOracle (t.clock + extra) t)
        comparison operands target w bytes len (hpos extra) hat
      rw [memCompare_other] at hs
      simp only [memCompare_other] at ht
      rw [hs]
      show ∃ extra, R (outcome (evaluate (other t.code t.compile t.compileOracle (t.clock + extra) t))) _
      simp only [ht]
      cases memCompare comparison operands t with
      | none => exact ⟨0, hR _⟩
      | some taken =>
        cases taken with
        | false =>
          exact next (incPc (decClock t)) (.same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) (.inl rfl)
        | true => exact jump target
    | locValue register target =>
      rcases target with ⟨a, b⟩
      have hs := evaluate_locValue (other code' compile oracle t.clock t)
        register a b w bytes len hclock hat'
      have ht := fun extra => evaluate_locValue { t with clock := t.clock + extra }
        register a b w bytes len (hpos extra) hat
      have hl : locToPc a b (other code' compile oracle t.clock t).code =
        locToPc a b t.code := hloc a b
      rw [hl] at hs
      rw [hs]
      simp only [ht]
      cases locToPc a b t.code with
      | none => exact ⟨0, hR _⟩
      | some => exact next _ (.locValue hat) (.inl rfl)
    | call target =>
      unfold_both
      rcases target with ⟨a, b⟩
      simp only [getPcValue, hloc, getRetLoc, hret]
      cases hpc : locToPc a b t.code with
      | none => exact ⟨0, hR _⟩
      | some pc =>
        cases getLabAfter (resultWidth := width) t.pc t.code with
        | none => exact ⟨0, hR _⟩
        | some location =>
          exact next (updPc pc (decClock (updReg t.linkReg location t)))
            ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ hmade h => (h.updReg t.linkReg fun a b _ =>
              (hmade t.pc w bytes len).2 _ hat a b).congr rfl rfl⟩ (.inr ⟨a, b, hpc⟩)
    | callFFI function =>
      unfold_both
      simp only [hloc]
      cases t.regs t.lenReg with
      | loc => exact ⟨0, hR _⟩
      | word length =>
      cases t.regs t.ptrReg with
      | loc => exact ⟨0, hR _⟩
      | word start =>
      cases t.regs t.len2Reg with
      | loc => exact ⟨0, hR _⟩
      | word length2 =>
      cases t.regs t.ptr2Reg with
      | loc => exact ⟨0, hR _⟩
      | word start2 =>
      cases t.regs t.linkReg with
      | word => exact ⟨0, hR _⟩
      | loc a b =>
      simp only
      cases readBytearrayWordHOL start length.toNat
          (memLoadByteAuxExact t.memory t.memDomain t.be) with
      | none => exact ⟨0, hR _⟩
      | some configuration =>
      cases readBytearrayWordHOL start2 length2.toNat
          (memLoadByteAuxExact t.memory t.memDomain t.be) with
      | none => exact ⟨0, hR _⟩
      | some bytes =>
      cases hpc : locToPc a b t.code with
      | none => exact ⟨0, hR _⟩
      | some pc =>
      simp only
      cases callFFIHOL t.ffi (.extCall function) configuration bytes with
      | final => exact ⟨0, hR _⟩
      | ret ffi returned =>
        exact next { t with
          memory := writeBytearrayExact start2 returned t.memory t.memDomain t.be
          ffi := ffi
          ioRegs := holShiftSeq 1 t.ioRegs
          ioFpRegs := holShiftSeq 1 t.ioFpRegs
          regs := fun r => getRegValue (t.ioRegs 0 (.extCall function) r)
            (t.regs r) WordLocW.word
          fpRegs := fun r => t.ioFpRegs 0 r
          pc := pc
          clock := t.clock - 1 } (.ffi _ _ _ _ _ _ _ _ _) (.inr ⟨a, b, hpc⟩)

theorem step_same (t : LabSem.State width C F) (code' : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (hclock : t.clock ≠ 0) {line : LabLineHOL width}
    (hat : asmFetchAux t.pc t.code = some line) (hat' : asmFetchAux t.pc code' = some line)
    (hno : ∀ w bytes len, line ≠ .labAsm .install w bytes len)
    (hloc : ∀ a b, locToPc a b code' = locToPc a b t.code)
    (hret : getLabAfter (resultWidth := width) t.pc code' = getLabAfter t.pc t.code)
    (next : ∀ t' : LabSem.State width C F, Follows t t' →
      (t'.pc = t.pc + 1 ∨ ∃ a b, locToPc a b t.code = some t'.pc) →
      ∃ extra, outcome (evaluate { t' with clock := t.clock + extra - 1 }) =
        outcome (evaluate (other code' compile oracle (t.clock - 1) t'))) :
    ∃ extra, outcome (evaluate { t with clock := t.clock + extra }) =
      outcome (evaluate (other code' compile oracle t.clock t)) :=
  step_related (R := Eq) (fun _ => rfl) t code' compile oracle hclock hat hat' hno hloc hret next

/-- What a state has as compiler and as source of code to install does not matter, if its code
installs nothing. -/
theorem semantics_installNothing (t : LabSem.State width C F)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (h : noInstall t.code) :
    semantics { t with compile := compile, compileOracle := oracle } = semantics t := by
  refine semantics_eq_of_clock _ t fun clock => ?_
  have main : ∀ n (t : LabSem.State width C F), t.clock = n → noInstall t.code → ∃ extra,
      outcome (evaluate { t with clock := t.clock + extra }) =
        outcome (evaluate (other t.code compile oracle t.clock t)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t hn hno
      by_cases hclock : t.clock = 0
      · refine ⟨0, ?_⟩
        rw [evaluate_clock_zero { t with clock := t.clock + 0 } hclock,
          evaluate_clock_zero (other t.code compile oracle t.clock t) hclock]
        rfl
      cases hat : asmFetchAux t.pc t.code with
      | none =>
        refine ⟨0, ?_⟩
        rw [evaluate_none { t with clock := t.clock + 0 } hclock hat,
          evaluate_none (other t.code compile oracle t.clock t) hclock hat]
        rfl
      | some line =>
        refine step_same t t.code compile oracle hclock hat hat
          (fun w bytes len he => hno _ _ _ _ (he ▸ hat)) (fun _ _ => rfl) rfl fun t' hstep _ => ?_
        obtain ⟨hcode, hc, -, -⟩ := hstep
        obtain ⟨extra, he⟩ := ih (t.clock - 1) (by omega) t' hc (hcode ▸ hno)
        refine ⟨extra, ?_⟩
        have hk : t.clock + extra - 1 = t'.clock + extra := by omega
        rw [hk, he, hcode, hc]
  obtain ⟨extra, he⟩ := main clock { t with clock := clock } rfl h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  exact ⟨extra, h1, h2⟩

end Step

end Flapjack.Compiler.Backend.LabProps
