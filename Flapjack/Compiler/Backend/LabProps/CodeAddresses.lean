module

public import Flapjack.Compiler.Backend.LabSem.Evaluate

@[expose] public section

/-!
# Where code addresses come from

labLang code makes a code address only with a `LocValue`, a `Call` or an `Install`. All other
instructions copy one between registers and memory, or need a word. `LabelsIn` says which
code addresses a state can have; `Follows` is what a step keeps.
-/

namespace Flapjack.Compiler.Backend.LabProps

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width] {C F : Type} {P : Nat → Nat → Prop}

/-- Every code address in a register or in an aligned word of the memory is a label of `P`. -/
structure LabelsIn (P : Nat → Nat → Prop) (s : LabSem.State width C F) : Prop where
  regs : ∀ r a b, s.regs r = .loc a b → P a b
  memory : ∀ x : BitVec width, x.toNat % (width / 8) = 0 → ∀ a b, s.memory x = .loc a b → P a b

namespace LabelsIn

variable {s s' : LabSem.State width C F}

theorem congr (h : LabelsIn P s) (hr : s'.regs = s.regs) (hm : s'.memory = s.memory) :
    LabelsIn P s' :=
  ⟨fun r a b hv => h.regs r a b (by rw [← hr]; exact hv),
    fun x hx a b hv => h.memory x hx a b (by rw [← hm]; exact hv)⟩

/-- Registers that are as before or have a word. -/
theorem setRegs (h : LabelsIn P s) (regs : Nat → WordLocW width)
    (hr : ∀ r a b, regs r = .loc a b → P a b) : LabelsIn P { s with regs := regs } :=
  ⟨hr, h.memory⟩

theorem updReg (h : LabelsIn P s) (register : Nat) {value : WordLocW width}
    (hv : ∀ a b, value = .loc a b → P a b) : LabelsIn P (LabSem.updReg register value s) :=
  h.setRegs _ fun r a b hr => by
    split at hr
    · exact hv a b hr
    · exact h.regs r a b hr

theorem updWord (h : LabelsIn P s) (register : Nat) (word : BitVec width) :
    LabelsIn P (LabSem.updReg register (.word word) s) :=
  h.updReg register (by simp)

/-- A memory in which every word is as before or not a code address. -/
theorem setMemory (h : LabelsIn P s) (memory : BitVec width → WordLocW width)
    (hm : ∀ x, memory x = s.memory x ∨ ∃ w, memory x = .word w) :
    LabelsIn P { s with memory := memory } := by
  refine ⟨h.regs, fun x hx a b hv => ?_⟩
  have hv : memory x = .loc a b := hv
  rcases hm x with hm | ⟨w, hm⟩
  · exact h.memory x hx a b (hm ▸ hv)
  · rw [hm] at hv; simp at hv

theorem updMem (h : LabelsIn P s) (address : BitVec width) {value : WordLocW width}
    (hv : ∀ a b, value = .loc a b → P a b) : LabelsIn P (LabSem.updMem address value s) := by
  refine ⟨h.regs, fun x hx a b hm => ?_⟩
  simp only [LabSem.updMem] at hm
  split at hm
  · exact hv a b hm
  · exact h.memory x hx a b hm

end LabelsIn

theorem memStoreByteAuxExact_words {memory memory' : BitVec width → WordLocW width}
    {domain : BitVec width → Bool} {be : Bool} {address : BitVec width} {byte : BitVec 8}
    (h : memStoreByteAuxExact memory domain be address byte = some memory') (x : BitVec width) :
    memory' x = memory x ∨ ∃ w, memory' x = .word w := by
  unfold memStoreByteAuxExact at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h
      dsimp only
      split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · simp at h
  · simp at h

theorem memStore32Exact_words {memory memory' : BitVec width → WordLocW width}
    {domain : BitVec width → Bool} {be : Bool} {address : BitVec width} {value : BitVec 32}
    (h : memStore32Exact memory domain be address value = some memory') (x : BitVec width) :
    memory' x = memory x ∨ ∃ w, memory' x = .word w := by
  unfold memStore32Exact at h
  split at h
  · split at h
    · split at h
      · obtain rfl := Option.some.inj h
        dsimp only
        split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
      · simp at h
    · simp at h
  · simp at h

theorem writeBytearrayExact_words (memory : BitVec width → WordLocW width)
    (domain : BitVec width → Bool) (be : Bool) (bytes : List (BitVec 8)) (address x : BitVec width) :
    writeBytearrayExact address bytes memory domain be x = memory x ∨
      ∃ w, writeBytearrayExact address bytes memory domain be x = .word w := by
  induction bytes generalizing address with
  | nil => exact .inl rfl
  | cons b bytes ih =>
    unfold writeBytearrayExact
    cases hm : memStoreByteAuxExact (writeBytearrayExact (address + 1) bytes memory domain be)
        domain be address b with
    | some m =>
      rcases memStoreByteAuxExact_words hm x with h | h
      · simp only [h]; exact ih _
      · exact .inr h
    | none => exact .inl rfl

theorem asmInst_labels (instruction : HolInst width) {s : LabSem.State width C F}
    (h : LabelsIn P s) (hf : (asmInst instruction s).failed = false) :
    LabelsIn P (asmInst instruction s) := by
  cases instruction with
  | skip => exact h
  | const register value => exact h.updWord _ _
  | arith operation =>
    revert hf
    cases operation <;> simp only [asmInst, arithUpd]
    all_goals repeat' first
      | (intro hf; simp [assertState] at hf; done)
      | exact fun _ => h.updWord _ _
      | exact fun _ => (h.updWord _ _).updWord _ _
      | exact fun _ => (h.updWord _ _).congr rfl rfl
      | exact fun _ => ((h.updWord _ _).updWord _ _).congr rfl rfl
      | exact fun _ => h.updReg _ fun a b hv => h.regs _ a b hv
      | split
  | mem operator register address =>
    revert hf
    cases operator <;> simp only [asmInst, memOp, memLoad, memStore, memLoad32, memStore32,
      memLoadByte, memStoreByte, memLoadU]
    case load =>
      split
      · intro hf; simp [assertState] at hf
      · intro hf
        have hx : (‹BitVec width› : BitVec width).toNat % (width / 8) = 0 := by
          simp only [assertState, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
            decide_eq_true_eq] at hf
          simp_all
        exact (h.updReg register fun a b hv => h.memory _ hx a b hv).congr rfl rfl
    case store =>
      split
      · intro hf; simp [assertState] at hf
      · exact fun _ => (h.updMem _ fun a b hv => h.regs _ a b hv).congr rfl rfl
    all_goals repeat' first
      | (intro hf; simp [assertState] at hf; done)
      | exact fun _ => h.updWord _ _
      | exact fun _ => h.setMemory _ (memStoreByteAuxExact_words ‹_›)
      | exact fun _ => h.setMemory _ (memStore32Exact_words ‹_›)
      | split
  | fp operation =>
    revert hf
    cases operation <;> simp only [asmInst, fpUpd]
    all_goals repeat' first
      | (intro hf; simp [assertState] at hf; done)
      | exact fun _ => h.updWord _ _
      | exact fun _ => (h.updWord _ _).updWord _ _
      | exact fun _ => h.congr rfl rfl
      | split

theorem asmExt_labels (instruction : AsmExt) {s : LabSem.State width C F} (h : LabelsIn P s)
    (hf : (asmExt instruction s).failed = false) : LabelsIn P (asmExt instruction s) := by
  cases instruction with
  | storeImm base offset value =>
    simp only [asmExt, storeValue]
    split
    · exact h.congr rfl rfl
    · exact (h.updMem _ (by simp)).congr rfl rfl
  | address operation address =>
    revert hf
    simp only [asmExt, asmAddress]
    split
    · exact fun hf => asmInst_labels _ h hf
    · exact fun _ => h.congr rfl rfl

theorem shareMemOp_labels {operator : HolMemop} {register : Nat} {address : HolAddr width}
    {s s' : LabSem.State width C F} {result : HolFfiResult F}
    (h : shareMemOp operator register address s = some (result, s')) (hs : LabelsIn P s) :
    LabelsIn P s' := by
  cases operator <;> simp only [shareMemOp, shareMemLoad, shareMemStore] at h
  all_goals repeat' first
    | (simp at h; done)
    | split at h
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    first
      | exact hs
      | exact hs.congr rfl rfl
      | exact (hs.updWord register _).congr rfl rfl

/-! ## What a step keeps -/

/-- The registers for the FFI and for the return address are the same. -/
structure SameNames (s s' : LabSem.State width C F) : Prop where
  ptr : s'.ptrReg = s.ptrReg
  len : s'.lenReg = s.lenReg
  ptr2 : s'.ptr2Reg = s.ptr2Reg
  len2 : s'.len2Reg = s.len2Reg
  link : s'.linkReg = s.linkReg

theorem asmInst_names (instruction : HolInst width) (s : LabSem.State width C F) :
    SameNames s (asmInst instruction s) := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3, h4, h5⟩ := asmInstConsts instruction s
  exact ⟨h1, h2, h3, h4, h5⟩

theorem asmExt_names (instruction : AsmExt) (s : LabSem.State width C F) :
    SameNames s (asmExt instruction s) := by
  cases instruction with
  | storeImm =>
    simp only [asmExt, storeValue]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | address operation address =>
    simp only [asmExt, asmAddress]
    split
    · exact asmInst_names _ s
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shareMemOp_names {operator : HolMemop} {register : Nat} {address : HolAddr width}
    {s s' : LabSem.State width C F} {result : HolFfiResult F}
    (h : shareMemOp operator register address s = some (result, s')) : SameNames s s' := by
  cases operator <;> simp only [shareMemOp, shareMemLoad, shareMemStore] at h
  all_goals repeat' first
    | (simp at h; done)
    | split at h
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every code address that a line of the code makes is a label of `P`. -/
def LabelsMade (P : Nat → Nat → Prop) (code : LabProgHOL width) : Prop :=
  ∀ pc w bytes len,
    (∀ register a b, asmFetchAux pc code = some (.labAsm (.locValue register (.lab a b)) w bytes len) →
      P a b) ∧
    ∀ target, asmFetchAux pc code = some (.labAsm (.call target) w bytes len) → ∀ a b, P a b

/-- What holds for the state after a step, other than an `Install`. -/
structure Follows (s s' : LabSem.State width C F) : Prop where
  code : s'.code = s.code
  clock : s'.clock = s.clock - 1
  names : SameNames s s'
  labels : ∀ P, LabelsMade P s.code → LabelsIn P s → LabelsIn P s'

/-- Only the position, the clock and the like change. -/
theorem Follows.same {s s' : LabSem.State width C F} (hcode : s'.code = s.code)
    (hclock : s'.clock = s.clock - 1) (hnames : SameNames s s') (hr : s'.regs = s.regs)
    (hm : s'.memory = s.memory) : Follows s s' :=
  ⟨hcode, hclock, hnames, fun _ _ h => h.congr hr hm⟩

theorem Follows.inst (instruction : HolInst width) (s : LabSem.State width C F) (pc : Nat)
    (hf : (asmInst instruction s).failed = false) :
    Follows s { asmInst instruction s with pc := pc, clock := s.clock - 1 } where
  code := (asmInstConsts instruction s).2.1
  clock := rfl
  names := by obtain ⟨h1, h2, h3, h4, h5⟩ := asmInst_names instruction s; exact ⟨h1, h2, h3, h4, h5⟩
  labels := fun _ _ h => (asmInst_labels instruction h hf).congr rfl rfl

theorem Follows.ext (instruction : AsmExt) (s : LabSem.State width C F) (pc : Nat)
    (hf : (asmExt instruction s).failed = false) :
    Follows s { asmExt instruction s with pc := pc, clock := s.clock - 1 } where
  code := (asmExtConsts instruction s).2.1
  clock := rfl
  names := by obtain ⟨h1, h2, h3, h4, h5⟩ := asmExt_names instruction s; exact ⟨h1, h2, h3, h4, h5⟩
  labels := fun _ _ h => (asmExt_labels instruction h hf).congr rfl rfl

theorem Follows.locValue {s : LabSem.State width C F} {register a b : Nat} {w : BitVec width}
    {bytes : List (BitVec 8)} {len : Nat}
    (hat : asmFetchAux s.pc s.code = some (.labAsm (.locValue register (.lab a b)) w bytes len)) :
    Follows s (incPc (decClock (LabSem.updReg register (labToLoc (.lab a b)) s))) where
  code := rfl
  clock := rfl
  names := ⟨rfl, rfl, rfl, rfl, rfl⟩
  labels := fun P hmade h => (h.updReg register (value := labToLoc (.lab a b)) fun a' b' hv => by
    simp only [labToLoc, WordLocW.loc.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact (hmade _ _ _ _).1 _ _ _ hat).congr rfl rfl

/-- After an FFI call every register is as before or has a word, and so has the memory. -/
theorem Follows.ffi (s : LabSem.State width C F) (start : BitVec width) (returned : List (BitVec 8))
    (ffi : HolFfiState F) (given : Nat → Option (BitVec width))
    (ioRegs : Nat → HolFfiName → Nat → Option (BitVec width)) (ioFpRegs : Nat → Nat → BitVec 64)
    (fpRegs : Nat → BitVec 64) (pc : Nat) :
    Follows s { s with
      memory := writeBytearrayExact start returned s.memory s.memDomain s.be
      ffi := ffi
      ioRegs := ioRegs
      ioFpRegs := ioFpRegs
      regs := fun r => getRegValue (given r) (s.regs r) WordLocW.word
      fpRegs := fpRegs
      pc := pc
      clock := s.clock - 1 } where
  code := rfl
  clock := rfl
  names := ⟨rfl, rfl, rfl, rfl, rfl⟩
  labels := fun P _ h => by
    have h1 := (h.setMemory _ (writeBytearrayExact_words s.memory s.memDomain s.be returned start))
    refine (h1.setRegs (fun r => getRegValue (given r) (s.regs r) WordLocW.word)
      fun r a b hv => ?_).congr rfl rfl
    cases hg : given r with
    | none => rw [hg] at hv; exact h.regs r a b hv
    | some => rw [hg] at hv; simp [getRegValue] at hv

end Flapjack.Compiler.Backend.LabProps
