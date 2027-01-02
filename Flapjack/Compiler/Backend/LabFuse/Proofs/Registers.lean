module

public import Flapjack.Compiler.Backend.LabFuse
public import Flapjack.Compiler.Backend.LabSem.MemOperandProps

@[expose] public section

/-!
# What a dead register can hold does not matter
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack

/-- The registers agree, except for dead ones. -/
def SameBut {α : Type} (dead : Dead) (r r' : Nat → α) : Prop :=
  ∀ x, dead.getLsbD x = false → r x = r' x

namespace SameBut

variable {α : Type} {dead : Dead} {r r' : Nat → α}

theorem refl (dead : Dead) (r : Nat → α) : SameBut dead r r := fun _ _ => rfl

theorem eq (h : SameBut 0 r r') : r = r' := funext fun x => h x (by simp)

theorem mono {dead' : Dead} (h : SameBut dead r r')
    (hd : ∀ x, dead.getLsbD x = true → dead'.getLsbD x = true) : SameBut dead' r r' := by
  intro x hx
  refine h x ?_
  cases hb : dead.getLsbD x with
  | false => rfl
  | true => rw [hd x hb] at hx; exact absurd hx (by simp)

theorem read {register : Nat} (h : SameBut (dead.read register) r r') :
    SameBut dead r r' ∧ r register = r' register := by
  refine ⟨fun x hx => h x (by simp [Dead.read, hx]), h register ?_⟩
  by_cases hlt : register < 16
  · simp [Dead.read, BitVec.getLsbD_twoPow, hlt]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem and_left {d1 d2 : Dead} (h : SameBut (d1 &&& d2) r r') : SameBut d1 r r' :=
  h.mono fun x hx => by simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hx; exact hx.1

theorem and_right {d1 d2 : Dead} (h : SameBut (d1 &&& d2) r r') : SameBut d2 r r' :=
  h.mono fun x hx => by simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hx; exact hx.2

/-- A write only of the registers on the left, to a dead one. -/
theorem dropWrite {register : Nat} (h : SameBut (dead.write register) r r')
    (hd : dead.getLsbD register = true) (v : α) :
    SameBut dead (fun x => if x = register then v else r x) r' := by
  intro x hx
  have hne : x ≠ register := fun he => by rw [he, hd] at hx; exact absurd hx (by simp)
  simp only [hne, ↓reduceIte]
  refine h x ?_
  simp [Dead.write, BitVec.getLsbD_twoPow, hx, Ne.symm hne]

theorem write {register : Nat} (h : SameBut (dead.write register) r r') (v : α) :
    SameBut dead (fun x => if x = register then v else r x)
      (fun x => if x = register then v else r' x) := by
  intro x hx
  by_cases he : x = register
  · simp [he]
  · simp only [he, ↓reduceIte]
    refine h x ?_
    simp [Dead.write, BitVec.getLsbD_twoPow, hx, Ne.symm he]

end SameBut

variable {width : Nat} [NeZero width] {C F : Type}

/-- The same state with other registers. -/
def withRegs (r : Nat → WordLocW width) (s : LabSem.State width C F) : LabSem.State width C F :=
  { s with regs := r }

theorem readOperand_same {dead : Dead} {operand : HolRegImm width} (s : LabSem.State width C F)
    {r' : Nat → WordLocW width} (h : SameBut (dead.readOperand operand) s.regs r') :
    SameBut dead s.regs r' ∧ regImm operand (withRegs r' s) = regImm operand s := by
  cases operand with
  | reg register => exact ⟨h.read.1, h.read.2.symm⟩
  | imm => exact ⟨h, rfl⟩

/-- What an instruction does with other values in registers that are dead before it: it fails in
the same cases, and otherwise the results differ only in registers that are dead after it. -/
theorem asmInst_dead (instruction : HolInst width) (dead : Dead) (s : LabSem.State width C F)
    (r' : Nat → WordLocW width) (h : SameBut (instDead instruction dead) s.regs r') :
    (asmInst instruction (withRegs r' s)).failed = (asmInst instruction s).failed ∧
      ((asmInst instruction s).failed = false → ∃ r'',
        asmInst instruction (withRegs r' s) = withRegs r'' (asmInst instruction s) ∧
          SameBut dead (asmInst instruction s).regs r'') := by
  have same : instDead instruction dead = 0 →
      (asmInst instruction (withRegs r' s)).failed = (asmInst instruction s).failed ∧
      ((asmInst instruction s).failed = false → ∃ r'',
        asmInst instruction (withRegs r' s) = withRegs r'' (asmInst instruction s) ∧
          SameBut dead (asmInst instruction s).regs r'') := by
    intro h0
    rw [h0] at h
    rw [← h.eq]
    exact ⟨rfl, fun _ => ⟨_, rfl, SameBut.refl _ _⟩⟩
  cases instruction with
  | skip => exact ⟨rfl, fun _ => ⟨r', rfl, h⟩⟩
  | const register value => exact ⟨rfl, fun _ => ⟨_, rfl, h.write _⟩⟩
  | fp => exact same rfl
  | arith operation =>
    cases operation with
    | binop operator r1 r2 operand =>
      obtain ⟨hA, ho⟩ := readOperand_same s h
      obtain ⟨hB, h2⟩ := hA.read
      clear h same
      have h2 : (withRegs r' s).regs r2 = s.regs r2 := h2.symm
      simp only [asmInst, arithUpd, ho, h2]
      split
      · exact ⟨rfl, fun _ => ⟨_, rfl, hB.write _⟩⟩
      · clear hA ho
        cases operand <;> dsimp only <;> split
        all_goals first
          | exact ⟨rfl, fun _ => ⟨_, rfl, hB.write _⟩⟩
          | exact ⟨rfl, fun hf => by simp [assertState] at hf⟩
    | shift operator r1 r2 operand =>
      obtain ⟨hA, ho⟩ := readOperand_same s h
      obtain ⟨hB, h2⟩ := hA.read
      clear h same
      have h2 : (withRegs r' s).regs r2 = s.regs r2 := h2.symm
      simp only [asmInst, arithUpd, ho, h2]
      split
      · exact ⟨rfl, fun _ => ⟨_, rfl, hB.write _⟩⟩
      · exact ⟨rfl, fun hf => by simp [assertState] at hf⟩
    | longMul r1 r2 r3 r4 =>
      obtain ⟨h, h4⟩ := h.read
      obtain ⟨h, h3⟩ := h.read
      have h3 : (withRegs r' s).regs r3 = s.regs r3 := h3.symm
      have h4 : (withRegs r' s).regs r4 = s.regs r4 := h4.symm
      simp only [asmInst, arithUpd, h3, h4]
      split
      · exact ⟨rfl, fun _ => ⟨_, rfl, (h.write _).write _⟩⟩
      · exact ⟨rfl, fun hf => by simp [assertState] at hf⟩
    | _ => exact same rfl
  | mem operator register address =>
    rcases address with ⟨base, offset⟩
    have load : asmIsLoad operator = true → SameBut dead
          (fun x => if x = register then s.regs x else s.regs x)
          (fun x => if x = register then s.regs x else r' x) ∧
        SameBut (dead.write register) s.regs r' ∧
          addrValue (.addr base offset) (withRegs r' s) = addrValue (.addr base offset) s := by
      intro hl
      have h : SameBut ((dead.write register).read base) s.regs r' := by
        simpa only [instDead, hl, ↓reduceIte] using h
      have hb : (withRegs r' s).regs base = s.regs base := h.read.2.symm
      refine ⟨?_, h.read.1, by simp only [addrValue, hb]⟩
      intro x hx
      by_cases he : x = register
      · simp [he]
      · simp only [he, ↓reduceIte]
        refine h.read.1 x ?_
        simp [Dead.write, BitVec.getLsbD_twoPow, hx, Ne.symm he]
    have store : asmIsLoad operator = false → SameBut dead s.regs r' ∧
        (withRegs r' s).regs register = s.regs register ∧
          addrValue (.addr base offset) (withRegs r' s) = addrValue (.addr base offset) s := by
      intro hl
      have h : SameBut ((dead.read register).read base) s.regs r' := by
        simpa only [instDead, hl, Bool.false_eq_true, ↓reduceIte] using h
      have hb : (withRegs r' s).regs base = s.regs base := h.read.2.symm
      exact ⟨h.read.1.read.1, h.read.1.read.2.symm, by simp only [addrValue, hb]⟩
    have mem1 : (withRegs r' s).memory = s.memory := rfl
    have mem2 : (withRegs r' s).memDomain = s.memDomain := rfl
    have mem3 : (withRegs r' s).be = s.be := rfl
    cases operator with
    | load | load8 | load32 | loadU =>
      obtain ⟨-, h, ha⟩ := load rfl
      simp only [asmInst, memOp, memLoad, memLoadByte, memLoad32, memLoadU, ha, mem1, mem2, mem3]
      repeat' first
        | exact ⟨rfl, fun _ => ⟨_, rfl, h.write _⟩⟩
        | exact ⟨rfl, fun hf => by simp [assertState] at hf⟩
        | split
    | store | store8 | store32 =>
      obtain ⟨h, hr, ha⟩ := store rfl
      simp only [asmInst, memOp, memStore, memStoreByte, memStore32, ha, hr, mem1, mem2, mem3]
      repeat' first
        | exact ⟨rfl, fun _ => ⟨_, rfl, h⟩⟩
        | exact ⟨rfl, fun hf => by simp [assertState] at hf⟩
        | split
    | load16 | store16 => exact ⟨rfl, fun hf => by simp [asmInst, memOp, assertState] at hf⟩

/-- What `displacement` and the instruction behind an address read. -/
theorem addressDead_same {operation : AddressOp} {address : AsmAddress} {dead : Dead}
    (s : LabSem.State width C F) {r' : Nat → WordLocW width}
    (h : SameBut (addressDead width operation address dead) s.regs r') :
    displacement address (withRegs r' s) = displacement address s ∧
      ∀ value : BitVec width, SameBut (instDead (operation.inst address.base value) dead) s.regs r' := by
  have hv : ∀ value : BitVec width, instDead (operation.inst address.base value) dead =
      instDead (operation.inst address.base (0 : BitVec width)) dead := by
    intro value; cases operation <;> rfl
  rcases address with ⟨base, _ | ⟨scale, index⟩, offset⟩
  · exact ⟨rfl, fun value => by rw [hv]; exact h⟩
  · have hi : (withRegs r' s).regs index = s.regs index := h.read.2.symm
    exact ⟨by simp only [displacement, hi], fun value => by rw [hv]; exact h.read.1⟩

/-- As `asmInst_dead`, for an instruction with an address. -/
theorem asmAddress_dead (operation : AddressOp) (address : AsmAddress) (dead : Dead)
    (s : LabSem.State width C F) (r' : Nat → WordLocW width)
    (h : SameBut (addressDead width operation address dead) s.regs r') :
    (asmExt (.address operation address) (withRegs r' s)).failed =
        (asmExt (.address operation address) s).failed ∧
      ((asmExt (.address operation address) s).failed = false → ∃ r'',
        asmExt (.address operation address) (withRegs r' s) =
            withRegs r'' (asmExt (.address operation address) s) ∧
          SameBut dead (asmExt (.address operation address) s).regs r'') := by
  obtain ⟨hd, hs⟩ := addressDead_same s h
  simp only [asmExt, asmAddress, hd]
  cases displacement address s with
  | none => exact ⟨rfl, fun hf => by simp [assertState] at hf⟩
  | some value => exact asmInst_dead _ dead s r' (hs value)

/-- An instruction changes only the registers of `lineWrites`. -/
theorem asmInst_writes {instruction : HolInst width} {bytes : List (BitVec 8)} {len : Nat}
    {written : List Nat} (hw : lineWrites (.asm (.asmi (.inst instruction)) bytes len) = some written)
    (s : LabSem.State width C F) {x : Nat} (hx : x ∉ written) :
    (asmInst instruction s).regs x = s.regs x := by
  cases instruction with
  | skip => rfl
  | fp => simp [lineWrites] at hw
  | const register =>
    obtain rfl := Option.some.inj hw
    have hx : x ≠ register := by simpa using hx
    simp [asmInst, updReg, hx]
  | arith operation =>
    cases operation with
    | binop | shift =>
      obtain rfl := Option.some.inj hw
      rename_i register _ _
      have hx : x ≠ register := by simpa using hx
      simp only [asmInst, arithUpd]
      repeat' first
        | rfl
        | (simp [binopUpd, updReg, assertState, hx]; done)
        | split
    | longMul r1 r2 r3 r4 =>
      obtain rfl := Option.some.inj hw
      have hx : x ≠ r1 ∧ x ≠ r2 := by simpa using hx
      simp only [asmInst, arithUpd]
      repeat' first
        | rfl
        | (simp [updReg, assertState, hx.1, hx.2]; done)
        | split
    | _ => simp [lineWrites] at hw
  | mem operator register address =>
    obtain rfl := Option.some.inj hw
    cases operator with
    | load | load8 | load32 | loadU | load16 =>
      have hx : x ≠ register := by simpa [asmIsLoad] using hx
      simp only [asmInst, memOp, memLoad, memLoadByte, memLoad32, memLoadU]
      repeat' first
        | rfl
        | (simp [updReg, assertState, hx]; done)
        | split
    | store | store8 | store32 | store16 =>
      simp only [asmInst, memOp, memStore, memStoreByte, memStore32]
      repeat' first
        | rfl
        | split

end Flapjack.Compiler.Backend.LabFuse
