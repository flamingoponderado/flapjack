module

public import Flapjack.Pancake.Proofs.PanToTarget.CompileSemanticsWords
public import Flapjack.Compiler.Backend.Semantics.TargetProps.MachineSemTotal

@[expose] public section


/-!
# A concrete program for the compiler correctness theorem

The part shared by `RiscVExample`, `X64Example`, `Arm8Example` and `Arm8L3Example`, which show
that the hypotheses of `panToTargetCompileSemantics` can hold together on each target. The
Pancake program is

```
fun 1 main() { st8 @base, 72; @put(@base, 1, @base, 0); return 0; }
```

This file fixes the memory layout, the initial Pancake state and the environment, and proves the
hypotheses (`exampleHypotheses`) for any target that supplies an initial machine state
(`ExampleMachine`) and the result of the compiler (`CompiledOk`). It also computes what the
source program does (`exSourceSemantics`).

What is chosen here rather than derived:

- memory: code at 4096, the bitmap at 8192, the heap from 16384 to 32768 and the stack from there
  to 65536; the five words that `panInstalled` requires at the start of the heap; zero elsewhere.
  There is no shared memory and no code buffer;
- the environment: an FFI call returns the given bytes, and the machine then continues at the
  return address with those bytes written to the second array; nothing else interferes.

The hypotheses are those with `panInstalled`. They imply the ones with `panInstalledWords`
(`panInstalledWords_of_panInstalled`), so the examples also cover
`panToTargetCompileSemanticsWords`.

Flapjack-only, like galette's `pan_to_targetProof/example.v`; HOL has no such example, so nothing
here carries an `@[hol]` tag.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL

/-! ## Memory -/

/-- Byte `n` of the initial memory outside the special words: the code from 4096, else 0. -/
def exByte (bytes : List (BitVec 8)) (n : Nat) : BitVec 8 :=
  if 4096 ≤ n then bytes.getD (n - 4096) 0 else 0

/-- The initial memory, by aligned words. -/
def exWord (bytes : List (BitVec 8)) (ad : BitVec 64) : BitVec 64 :=
  let n := ad.toNat
  if n = 16384 then 8192
  else if n = 16384 + 8 then 8200
  else if n = 16384 + 16 then 8200
  else if n = 16384 + 24 then BitVec.ofNat 64 (4096 + bytes.length)
  else if n = 16384 + 32 then BitVec.ofNat 64 (4096 + bytes.length)
  else if n = 8192 then 4
  else exByte bytes (n + 7) ++ exByte bytes (n + 6) ++ exByte bytes (n + 5) ++
    exByte bytes (n + 4) ++ exByte bytes (n + 3) ++ exByte bytes (n + 2) ++
    exByte bytes (n + 1) ++ exByte bytes n

/-- The initial memory, by bytes. -/
noncomputable def exMem (bytes : List (BitVec 8)) (ad : BitVec 64) : BitVec 8 :=
  HolByte.getByte ad (exWord bytes (holByteAlign ad)) false

/-- The program's addresses: the code, the bitmap, the heap and the stack. -/
def exProgAddresses (ad : BitVec 64) : Prop := 4096 ≤ ad.toNat ∧ ad.toNat < 65536

/-- Byte `k` of a word given by its eight bytes. -/
theorem getByte_append (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) (k : Nat) (hk : k < 8) :
    ((b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) >>> (8 * k)).setWidth 8 =
      [b0, b1, b2, b3, b4, b5, b6, b7][k]'hk := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases k <;> simp [hi] <;> grind

/-- The code is in memory. -/
theorem exMem_code {bytes : List (BitVec 8)} (hL : bytes.length ≤ 4096) (i : Nat)
    (hi : i < bytes.length) : exMem bytes (BitVec.ofNat 64 (4096 + i)) = bytes[i] := by
  have hn : (BitVec.ofNat 64 (4096 + i)).toNat = 4096 + i := by
    rw [BitVec.toNat_ofNat]; omega
  have ha : (holByteAlign (BitVec.ofNat 64 (4096 + i))).toNat = (4096 + i) / 8 * 8 := by
    rw [holByteAlign_toNat (Or.inr rfl), hn]
  unfold exMem exWord
  simp only [ha]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hk : (4096 + i) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : ∀ k, k = (4096 + i) % 8 → exByte bytes ((4096 + i) / 8 * 8 + k) = bytes[i] := by
    intro k hk'
    have e : (4096 + i) / 8 * 8 + k = 4096 + i := by omega
    rw [e, exByte, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    simp [hi]
  simp only [HolByte.getByte, HolByte.byteIndex, hn]
  have := getByte_append
    (exByte bytes ((4096 + i) / 8 * 8 + 7)) (exByte bytes ((4096 + i) / 8 * 8 + 6))
    (exByte bytes ((4096 + i) / 8 * 8 + 5)) (exByte bytes ((4096 + i) / 8 * 8 + 4))
    (exByte bytes ((4096 + i) / 8 * 8 + 3)) (exByte bytes ((4096 + i) / 8 * 8 + 2))
    (exByte bytes ((4096 + i) / 8 * 8 + 1)) (exByte bytes ((4096 + i) / 8 * 8)) _ hk
  generalize hkk : (4096 + i) % 8 = k at *
  simp only [Nat.reduceDiv, Bool.false_eq_true, ite_false]
  rw [this]
  interval_cases k <;> simpa using hb _ rfl

/-! ## The machine -/

/-- The register that holds the return address of an FFI call; register 0 on a target without a
link register, as in `ffiInterferOkHOL`. -/
def exLink {S Q : Type} (t : HolAsmTarget 64 S Q) : Nat :=
  match t.config.linkReg with | none => 0 | some n => n

/-- The machine configuration. `setMemPc` replaces the memory and the program counter of a machine
state. An FFI call writes the returned bytes to the second array and continues at the return
address; nothing else interferes. -/
def exMc {S Q : Type} (t : HolAsmTarget 64 S Q)
    (setMemPc : (BitVec 64 → BitVec 8) → BitVec 64 → S → S)
    (ptr len ptr2 len2 : Nat) (callee : List Nat) : MachineConfig 64 S Q where
  progAddresses := exProgAddresses
  sharedAddresses := fun _ => False
  ffiEntryPcs := [BitVec.ofNat 64 (4096 - 48)]
  ffiNames := [.extCall (ofString "put")]
  ptrReg := ptr
  lenReg := len
  ptr2Reg := ptr2
  len2Reg := len2
  ffiInterfer := fun _ x =>
    setMemPc (asmWriteBytearrayHOL (t.getReg x.2.2 ptr2) x.2.1 (t.getByte x.2.2))
      (t.getReg x.2.2 (exLink t)) x.2.2
  calleeSavedRegs := callee
  nextInterfer := fun _ ms => ms
  haltPc := BitVec.ofNat 64 (4096 - 16)
  ccachePc := BitVec.ofNat 64 (4096 - 32)
  ccacheInterfer := fun _ x =>
    setMemPc (t.getByte x.2.2) (t.getReg x.2.2 (exLink t)) x.2.2
  target := t
  mmioInfo := []

/-- What a target supplies: its `setMemPc`, and an initial machine state `ms`. -/
structure ExampleMachine {S Q : Type} (t : HolAsmTarget 64 S Q)
    (setMemPc : (BitVec 64 → BitVec 8) → BitVec 64 → S → S)
    (len ptr2 len2 : Nat) (bytes : List (BitVec 8)) (ms : S) : Prop where
  set_ok : ∀ m p x, t.stateOk x = true → holAligned t.config.codeAlignment p = true →
    t.stateOk (setMemPc m p x) = true
  set_pc : ∀ m p x, t.getPc (setMemPc m p x) = p
  set_byte : ∀ m p x, t.getByte (setMemPc m p x) = m
  set_reg : ∀ m p x, t.getReg (setMemPc m p x) = t.getReg x
  little : t.config.bigEndian = false
  pc_aligned : (BitVec.ofNat 64 (2 ^ t.config.codeAlignment - 1) &&& 4096) = 0
  link_ok : exLink t < t.config.regCount ∧ t.config.avoidRegs.contains (exLink t) = false
  ptr2_ok : ptr2 < t.config.regCount ∧ t.config.avoidRegs.contains ptr2 = false
  ok : t.stateOk ms = true
  pc : t.getPc ms = 4096
  mem : t.getByte ms = exMem bytes
  reg_len : t.getReg ms len = 16384
  reg_ptr2 : t.getReg ms ptr2 = 32768
  reg_len2 : t.getReg ms len2 = 65536

/-- `put` is the only FFI name, and it is not a shared-memory operation. -/
theorem exMmio : mmioPcsMinIndex [.extCall (ofString "put")] = some 1 := by
  apply mmioPcsMinIndex_eq_some
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨_, rfl⟩
  · intro j h1 h2
    simp at h2
    omega

section
variable {S Q : Type} {t : HolAsmTarget 64 S Q}
  {setMemPc : (BitVec 64 → BitVec 8) → BitVec 64 → S → S} {ptr len ptr2 len2 : Nat}
  {callee : List Nat} {bytes : List (BitVec 8)} {ms : S}

/-- The halt, cache-clear and FFI entry points are in front of the code. -/
theorem exStartPcOk : startPcOk (exMc t setMemPc ptr len ptr2 len2 callee) 4096 := by
  refine ⟨by simp [exMc, exProgAddresses], by simp [exMc, exProgAddresses], id, id,
    by simp only [exMc]; decide, by simp only [exMc]; decide, by decide, 1, exMmio, ?_, ?_, rfl⟩
  · intro index hi
    obtain rfl : index = 0 := by omega
    refine ⟨by simp [exMc, exProgAddresses, LabToTarget.ffiOffset], id, ?_, ?_, ?_⟩
    · simp only [exMc]; decide
    · simp only [exMc]; decide
    · simp only [exMc]; decide
  · intro index h
    simp [exMc] at h
    omega

/-- FFI calls behave as `ffi_interfer_ok` requires. -/
theorem exFfiInterferOk (H : ExampleMachine t setMemPc len ptr2 len2 bytes ms) :
    ffiInterferOkHOL 4096 (exMc t setMemPc ptr len ptr2 len2 callee) := by
  intro ms2 k index newBytes t1 bs bs2 i ⟨hlen, hi, hdom⟩
  have hi' : i = 1 := (Option.some.inj (exMmio.symm.trans hi)).symm
  subst hi'
  simp [exMc] at hlen
  refine ⟨?_, fun h => absurd h.1 (by omega)⟩
  intro _ h
  obtain ⟨-, -, -, ⟨hok, -, hmem, hreg, -⟩, hal⟩ := h
  have hl : t.getReg ms2 (exLink t) = t1.regs (exLink t) := hreg _ H.link_ok
  have hp : t.getReg ms2 ptr2 = t1.regs ptr2 := hreg _ H.ptr2_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact H.set_ok _ _ _ hok (by rw [hl]; exact hal)
  · exact (H.set_pc _ _ _).trans hl
  · intro a ha
    refine (congrFun (H.set_byte _ _ _) a).trans ?_
    simp only [hp]
    exact (memEqImpAsmWriteBytearrayEq _ _ _ _ _ (hmem a ha))
  · rintro r ⟨-, hr, hav⟩
    refine (congrFun (H.set_reg _ _ _) r).trans (hreg r ⟨hr, ?_⟩)
    simpa using hav

/-- Cache-clear calls behave as `ccache_interfer_ok` requires. -/
theorem exCcacheInterferOk (H : ExampleMachine t setMemPc len ptr2 len2 bytes ms) :
    ccacheInterferOkHOL 4096 (exMc t setMemPc ptr len ptr2 len2 callee) := by
  rintro ms2 t1 k a1 a2 ⟨⟨hok, -, hmem, hreg, -⟩, hal⟩
  have hl : t.getReg ms2 (exLink t) = t1.regs (exLink t) := hreg _ H.link_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact H.set_ok _ _ _ hok (by rw [hl]; exact hal)
  · exact (H.set_pc _ _ _).trans hl
  · intro a ha
    exact (congrFun (H.set_byte _ _ _) a).trans (hmem a ha)
  · rintro r ⟨-, hr, hav⟩
    refine (congrFun (H.set_reg _ _ _) r).trans (hreg r ⟨hr, ?_⟩)
    simpa using hav

end

/-! ## The installed program -/

/-- The machine reads the code from memory. -/
theorem exCode_loaded {bytes : List (BitVec 8)} (hL : bytes.length ≤ 4096)
    [DecidablePred exProgAddresses] : ∀ (bs : List (BitVec 8)) (i : Nat),
    i + bs.length = bytes.length → bytes.drop i = bs →
    readBytearrayWordHOL (byteWidth := 8) (BitVec.ofNat 64 (4096 + i)) bs.length
      (fun ad => if exProgAddresses ad then some (exMem bytes ad) else none) = some bs
  | [], _, _, _ => rfl
  | b :: bs, i, h, hd => by
    simp only [List.length_cons] at h
    have hi : i < bytes.length := by omega
    have hb : bytes[i] = b := by
      have := List.drop_eq_getElem_cons hi
      rw [hd] at this; exact (List.cons.inj this).1.symm
    have hb' : bytes.drop (i + 1) = bs := by
      have := List.drop_eq_getElem_cons hi
      rw [hd] at this; exact (List.cons.inj this).2.symm
    have hp : exProgAddresses (BitVec.ofNat 64 (4096 + i)) := by
      unfold exProgAddresses; rw [BitVec.toNat_ofNat]; omega
    have ih := exCode_loaded hL bs (i + 1) (by omega) hb'
    have e : BitVec.ofNat 64 (4096 + i) + 1 = BitVec.ofNat 64 (4096 + (i + 1)) := by
      rw [← Nat.add_assoc, BitVec.ofNat_add (4096 + i) 1]; rfl
    simp only [readBytearrayWordHOL, List.length_cons, readBytearrayGenericHOL] at ih ⊢
    rw [e, ih, ite_eq_left hp, exMem_code hL i hi, hb]
    rfl

/-- The code is outside the data memory. -/
theorem exCode_inMem {bytes : List (BitVec 8)} (hL : bytes.length ≤ 4096)
    {dm : BitVec 64 → Prop} (hdm : ∀ a, dm a → 8192 ≤ a.toNat) :
    ∀ (bs : List (BitVec 8)) (i : Nat), i + bs.length = bytes.length → bytes.drop i = bs →
    bytesInMemHOL (BitVec.ofNat 64 (4096 + i)) bs (exMem bytes) exProgAddresses dm
  | [], _, _, _ => trivial
  | b :: bs, i, h, hd => by
    simp only [List.length_cons] at h
    have hi : i < bytes.length := by omega
    have hdr := List.drop_eq_getElem_cons hi
    rw [hd] at hdr
    have hn : (BitVec.ofNat 64 (4096 + i)).toNat = 4096 + i := by
      rw [BitVec.toNat_ofNat]; omega
    refine ⟨by unfold exProgAddresses; omega, fun k => ?_, ?_, ?_⟩
    · have := hdm _ k; omega
    · rw [exMem_code hL i hi]; exact (List.cons.inj hdr).1.symm
    · have e : BitVec.ofNat 64 (4096 + i) + 1 = BitVec.ofNat 64 (4096 + (i + 1)) := by
        rw [← Nat.add_assoc, BitVec.ofNat_add (4096 + i) 1]; rfl
      rw [e]
      exact exCode_inMem hL hdm bs (i + 1) (by omega) (List.cons.inj hdr).2.symm

section
variable {S Q : Type} {t : HolAsmTarget 64 S Q}
  {setMemPc : (BitVec 64 → BitVec 8) → BitVec 64 → S → S} {ptr len ptr2 len2 : Nat}
  {callee : List Nat} {bytes : List (BitVec 8)} {ms : S}

/-- The region of the one bitmap word. -/
def exBitmaps (w : BitVec 64) : Bool := decide (8192 ≤ w.toNat ∧ w.toNat < 8200)

/-- The initial state of the assembly semantics. -/
noncomputable def exAsm (t : HolAsmTarget 64 S Q) (bytes : List (BitVec 8)) (ms : S) :
    AsmState 64 where
  regs := t.getReg ms
  fpRegs := t.getFpReg ms
  mem := exMem bytes
  memDomain := exProgAddresses
  pc := 4096
  lr := exLink t
  align := t.config.codeAlignment
  be := false
  failed := false

/-- The initial state satisfies `good_init_state`. -/
theorem exGoodInitState (H : ExampleMachine t setMemPc len ptr2 len2 bytes ms)
    (hL : bytes.length ≤ 4096) :
    goodInitState (exMc t setMemPc ptr len ptr2 len2 callee) ms bytes 0 (exAsm t bytes ms)
      (fun ad => .word (exWord bytes ad))
      (fun w => decide ((16384 : BitVec 64) ≤ w ∧ w < 65536) || exBitmaps w) (fun _ => false) := by
  classical
  have hdm : ∀ a, (decide ((16384 : BitVec 64) ≤ a ∧ a < 65536) || exBitmaps a) = true →
      8192 ≤ a.toNat ∧ a.toNat < 65536 := by
    intro a h
    simp [exBitmaps, BitVec.le_def, BitVec.lt_def] at h
    omega
  refine ⟨⟨H.ok, H.pc, fun a _ => congrFun H.mem a, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨rfl, H.little.symm, rfl, rfl, ?_⟩, H.pc.symm, exStartPcOk, H.pc_aligned, fun _ _ => rfl,
    exFfiInterferOk H, exCcacheInterferOk H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [exMc, exAsm, exLink]
    cases t.config.linkReg with
    | none => exact trivial
    | some n => exact rfl
  · unfold codeLoaded
    simp only [exMc]
    rw [H.pc, H.mem]
    exact exCode_loaded hL bytes 0 (by simp) rfl
  · exact exCode_inMem hL (fun a h => (hdm a h).1) bytes 0 (by simp) rfl
  · intro a h
    have := hdm a h
    exact ⟨by omega, this.2⟩
  · intro a h
    simp [exBitmaps, BitVec.le_def, BitVec.lt_def,
      holByteAlign_toNat (Or.inr rfl : goodDimindex 64)] at h ⊢
    omega
  · funext a; simp [exMc]
  · intro a h; cases h
  · simp [exMc]
  · intro a
    exact ⟨_, by simp only [exAsm, exMc, H.little]; rfl, rfl⟩
  · intro n hn; omega
  · omega

/-- The bitmap is the only word of its region. -/
theorem exBitmap_star {m : BitVec 64 → WordLocW 64} (hm : m 8192 = .word 4) :
    SetSep.star (Misc.wordList (8192 : BitVec 64) ([4].map WordLocW.word))
      (Misc.wordListExists
        (8192 + StackRemove.bytesInWord 64 * BitVec.ofNat 64 [(4 : BitVec 64)].length) 0)
      (SetSep.fun2Set (m, fun a => holByteAligned a = true ∧ exBitmaps a = true)) := by
  have hs : SetSep.fun2Set (m, fun a => holByteAligned a = true ∧ exBitmaps a = true) =
      fun entry => entry = ((8192 : BitVec 64), WordLocW.word (4 : BitVec 64)) := by
    funext e
    apply propext
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      obtain rfl : a = 8192 := by
        apply BitVec.eq_of_toNat_eq
        rw [holByteAligned_iff_mod (Or.inr rfl)] at h1
        simp [exBitmaps] at h1 h2 ⊢
        omega
      exact congrArg (Prod.mk _) hm
    · rintro rfl
      refine ⟨8192, ⟨?_, by decide⟩, congrArg (Prod.mk _) hm.symm⟩
      rw [holByteAligned_iff_mod (Or.inr rfl)]; rfl
  rw [hs]
  refine ⟨fun entry => entry = ((8192 : BitVec 64), WordLocW.word (4 : BitVec 64)),
    fun _ => False, ⟨by simp, fun _ h => h.2⟩, ?_, ?_⟩
  · exact ⟨_, fun _ => False, ⟨by simp, fun _ h => h.2⟩, rfl, rfl⟩
  · exact ⟨[], fun _ => False, fun _ => False, ⟨by simp, fun _ h => h.2⟩, rfl, rfl, rfl⟩

/-- The program is installed. -/
theorem exPanInstalled (H : ExampleMachine t setMemPc len ptr2 len2 bytes ms)
    (hL : bytes.length ≤ 4096) (pDom : BitVec 64 → Prop) :
    panInstalled bytes 0 [4] 0 (some [.extCall (ofString "put")]) (len, len2)
      (exMc t setMemPc ptr len ptr2 len2 callee) [] ms (fun ad => .word (exWord bytes ad))
      pDom (fun _ => False) := by
  refine ⟨exAsm t bytes ms, fun ad => .word (exWord bytes ad), 8192, exBitmaps, fun _ => false, ?_⟩
  have e1 : (exAsm t bytes ms).regs len = 16384 := H.reg_len
  have e2 : (exAsm t bytes ms).regs len2 = 65536 := H.reg_len2
  have e3 : (exMc t setMemPc ptr len ptr2 len2 callee).target.getPc ms = 4096 := H.pc
  have al : ∀ w : BitVec 64, w.toNat % 8 = 0 → holByteAligned w = true := fun w h =>
    (holByteAligned_iff_mod (Or.inr rfl) w).2 h
  dsimp only
  rw [e1, e2, e3]
  refine ⟨fun _ _ => rfl, exGoodInitState H hL, ?_, al _ (by decide), al _ (by decide),
    al _ (by decide), by decide, by decide, ?_, rfl, rfl, rfl, ?_, ?_, exBitmap_star rfl, rfl, ?_⟩
  · funext a; simp
  · intro w
    simp [exBitmaps, BitVec.le_def, BitVec.lt_def]
    omega
  · exact congrArg WordLocW.word (BitVec.ofNat_add 4096 bytes.length)
  · exact congrArg WordLocW.word (BitVec.ofNat_add 4096 bytes.length)
  · intro i hi
    obtain rfl : 1 = i := Option.some.inj (exMmio.symm.trans hi)
    refine ⟨rfl, rfl, ?_⟩
    simp only [LabToTarget.ffiOffset]
    omega
end

/-! ## The source program -/

section
open PanSemStateFiniteExact

/-- The body of `main`. -/
def exBody : ProgHOL 64 :=
  .seq (.storeByte .baseAddr (.const 72))
    (.seq (.extCall (ofString "put") .baseAddr (.const 1) .baseAddr (.const 0))
      (.return (.const 0)))

/-- The program. -/
def exProg : List (DeclHOL 64) :=
  [.function (FunDeclHOL.mk (ofString "main") false false [] exBody .one)]

/-- The FFI returns the bytes it is given. -/
def exFfi : HolFfiState Unit := initialHolFfiState (fun _ st _ bytes => .ret st bytes) ()

/-- The one observable event: `put` is called with the byte 72. -/
def exEvents : List HolIoEvent := [⟨.extCall (ofString "put"), [72], []⟩]

/-- The initial Pancake state. -/
def exS (bytes : List (BitVec 8)) : PanSemStateFiniteExact 64 Unit where
  locals := HolFiniteMapExact.empty
  globals := HolFiniteMapExact.empty
  structs := []
  code := HolFiniteMapExact.empty
  eshapes := HolFiniteMapExact.empty
  memory := fun ad => .word (exWord bytes ad)
  memaddrs := StackRemove.addresses 16384 2048
  shMemaddrs := fun _ => False
  clock := 0
  be := false
  ffi := exFfi
  baseAddr := 16384
  topAddr := 32768

/-- The base address is in the source memory. -/
theorem exBase_mem : StackRemove.addresses (16384 : BitVec 64) 2048 16384 := by
  rw [StackRemove.mem_addresses]; exact ⟨0, by decide, by decide⟩

/-- `main` calls `put` with the byte 72 and returns 0. -/
theorem exBody_run (s : PanSemStateFiniteExact 64 Unit)
    (hd : s.memaddrs = StackRemove.addresses 16384 2048) (hbe : s.be = false)
    (hffi : s.ffi = exFfi) (hb : s.baseAddr = 16384#64) :
    ∃ s', evaluateHOLFiniteState s exBody = (some (.returned (.val (.word 0))), s') ∧
      s'.ffi.ioEvents = exEvents := by
  have hm : s.memaddrs 16384#64 := by rw [hd]; exact exBase_mem
  cases hw : s.memory 16384#64 with
  | word w =>
  have hal : panByteAlignHOL 16384#64 = 16384#64 := by decide
  have h1 : ∃ v, evaluateHOLFiniteState s (.storeByte .baseAddr (.const 72)) =
      (none, { s with memory := (fun c =>
        if c = 16384#64 then .word (panSetByteHOL 16384#64 72#64 v false) else s.memory c) }) := by
    refine ⟨w, ?_⟩
    rw [evaluateHOLFiniteState_storeByte]
    simp [evalHOLExact, hb, panMemStoreByteWord8HOL, hal, hm, hw, hbe]
  obtain ⟨v, h1⟩ := h1
  have hg : panGetByteWord8HOL 16384#64 (panSetByteHOL 16384#64 72#64 v false) false = 72 := by
    apply BitVec.eq_of_toNat_eq
    simp [panGetByteWord8HOL, panSetByteHOL]
    omega
  have hr1 : readBytearrayWordHOL (byteWidth := 8) 16384#64 1
      (@panMemLoadByteWord8HOL 64 _ (fun c => if c = 16384#64 then
          .word (panSetByteHOL 16384#64 72#64 v false) else s.memory c) s.memaddrs
        (fun address => Classical.propDecidable (s.memaddrs address)) s.be) = some [72] := by
    simp [readBytearrayWordHOL, readBytearrayGenericHOL, panMemLoadByteWord8HOL, hal, hm, hbe, hg]
  rw [exBody, evaluateHOLFiniteState_seq_line780, h1]
  dsimp only
  rw [evaluateHOLFiniteState_seq_line780, evaluateHOLFiniteState_extCall_source]
  have hcall : callFFIHOL exFfi (.extCall (ofString "put")) [72#8] [] =
      .ret { exFfi with ioEvents := exEvents } [] := rfl
  simp [evalHOLFinite, evalHOLExact, hb, hffi, hr1, readBytearrayWordHOL, readBytearrayGenericHOL,
    hcall, shapeOfHOLExact, emptyLocalsHOLFinite, ofExact]

/-- The source program terminates after the one FFI call. -/
theorem exSourceSemantics (bytes : List (BitVec 8)) :
    semanticsDecls (exS bytes) (ofString "main") exProg = .terminate .success exEvents := by
  classical
  obtain ⟨s0, hs0, hcode, hmem, hbe, hffi, hbase⟩ : ∃ s0 : PanSemStateFiniteExact 64 Unit,
      semanticsDecls (exS bytes) (ofString "main") exProg = semantics s0 (ofString "main") ∧
      s0.code.lookup (ofString "main") = some ([], exBody, .one) ∧
      s0.memaddrs = StackRemove.addresses 16384 2048 ∧ s0.be = false ∧ s0.ffi = exFfi ∧
      s0.baseAddr = 16384#64 := by
    refine ⟨{ exS bytes with
        code := (exS bytes).code.update (ofString "main", ([], exBody, .one)) },
      ?_, ?_, rfl, rfl, rfl, rfl⟩
    · rfl
    · rfl
  have hlookup : ∃ callee, PanSemStateFiniteExact.lookupCodeHOLFinite s0.code.lookup
      (ofString "main") ([] : List (ValueHOL 64)) = some (exBody, callee, ShapeHOL.one) := by
    unfold PanSemStateFiniteExact.lookupCodeHOLFinite
    split
    · rename_i h
      simp [lookupCodeHOLExact, hcode] at h
    · rename_i b c r h
      simp [lookupCodeHOLExact, hcode] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨_, rfl⟩
  obtain ⟨callee, hlookup⟩ := hlookup
  have h0 : evaluateHOLFiniteState { s0 with clock := 0 } (.call none (ofString "main") []) =
      (some .timeOut, emptyLocalsHOLFinite { s0 with clock := 0 }) :=
    evaluateHOLFiniteState_call_clock_zero _ _ _ _ [] exBody callee .one
      (by simp [evalListHOLFinite, evalListHOLExact]) hlookup rfl
  have hC : ∀ k, k ≠ 0 → ∃ s', evaluateHOLFiniteState { s0 with clock := k }
      (.call none (ofString "main") []) = (some (.returned (.val (.word 0))), s') ∧
      s'.ffi.ioEvents = exEvents := by
    intro k hk
    obtain ⟨s', e, hio⟩ := exBody_run (callEntryStateHOLFinite { s0 with clock := k } callee)
      hmem hbe hffi hbase
    exact ⟨_, evaluateHOLFiniteState_call_return_none _ _ _ _ [] exBody callee .one s'
      (by simp [evalListHOLFinite, evalListHOLExact]) hlookup hk e
      (by simp [shapeOfHOLExact, shapeEqHOL]), hio⟩
  rw [hs0, semantics]
  dsimp only
  rw [ite_eq_right]
  · rw [Flapjack.HolLList.holOptionSome_eq_some (x := .terminate .success exEvents)]
    · obtain ⟨s', e, hio⟩ := hC 1 (by decide)
      exact ⟨1, s', _, .success, e, rfl, by rw [hio]⟩
    · rintro y ⟨k, t, r, o, e, ho, rfl⟩
      by_cases hk : k = 0
      · subst hk; rw [h0] at e; cases e; exact ho.elim
      · obtain ⟨s', e', hio⟩ := hC k hk
        rw [e'] at e; cases e; rw [hio]; exact congrArg (HolBehaviour.terminate · _) ho
  · rintro ⟨k, hk⟩
    by_cases h : k = 0
    · subst h; rw [h0] at hk; exact hk
    · obtain ⟨s', e', -⟩ := hC k h
      rw [e'] at hk; exact hk

end

/-! ## The compiler -/

/-- The compiler compares names with a classical decision procedure. This equation lets `cbv`
compute with the ordinary one. -/
theorem propDecidable_mlString (a b : MlString) :
    Classical.propDecidable (a = b) = instDecidableEqMlString a b := Subsingleton.elim _ _

/-- What the example needs to know about the compiler's output. -/
def CompiledOk (r : Option (List (BitVec 8) × List (BitVec 64) × Backend.Config) × Option Nat) :
    Prop :=
  ∃ bytes c', r = (some (bytes, [4], c'), some 2) ∧ bytes.length ≤ 4096 ∧
    c'.labConf.ffiNames = some [.extCall (ofString "put")] ∧ c'.labConf.shmemExtra = []

/-- `remove_labels_loop` when its first round succeeds. -/
theorem removeLabelsLoop_done {cfg : AsmConfigExact 64} {clock pos : Nat}
    {init labs labs' : Spt (Spt Nat)} {ffis : List HolFfiName} {sl sl' sl'' sl3 sl4}
    (h1 : LabToTarget.computeLabelsAlt pos sl init = labs)
    (h2 : LabToTarget.encSecsAgain pos labs ffis cfg.encode sl = (sl', true))
    (h3 : LabToTarget.updLabLen pos sl' = sl'')
    (h4 : LabToTarget.computeLabelsAlt pos sl'' init = labs')
    (h5 : LabToTarget.encSecsAgain pos labs' ffis cfg.encode sl'' = (sl3, true))
    (h6 : LabToTarget.padCode (cfg.encode (.inst .skip)) sl3 = sl4)
    (h7 : LabToTarget.allEncOkLight cfg sl4 = true)
    (h8 : LabToTarget.zeroLabsAccExist labs' sl4 = true) :
    LabToTarget.removeLabelsLoop clock cfg pos init ffis sl = some (sl4, labs') := by
  rw [LabToTarget.removeLabelsLoop]; dsimp only
  rw [h1, h2]; dsimp only; rw [h3, h4, h5]; dsimp only; rw [h6, h7, h8]; rfl

/-- The compiler run on the example, pass by pass. -/
theorem compiledOk_of_passes {S Q : Type} {mc : MachineConfig 64 S Q} {conf : Backend.Config}
    (cfg : AsmConfigExact 64) (hcfg : mc.target.config = cfg)
    {w0 w1 wc fs sp lab fil ffis sl secs labs}
    (h0 : panToWordCompileProgHOL cfg.isa exProg = w0)
    (h1 : (WordToWord.compile conf.wordToWordConf cfg w0).2 = w1)
    (h2 : WordToStack.Native.compileNative cfg false w1 = ([4], wc, fs, sp))
    (h3 : WordDepth.maxDepth wc.stackFrameSize
      (WordDepth.fullCallGraph BvlToBvi.initGlobalsLocation (sptFromAList w1)) = some 2)
    (h4 : StackToLab.compile conf.stackConf conf.dataConf
      (2 * DataToWord.maxHeapLimit 64 conf.dataConf - 1)
      (cfg.regCount - (cfg.avoidRegs.length + 3)) cfg.addrOffset sp = lab)
    (h5 : LabFilter.filterSkip lab = fil)
    (h6 : LabToTarget.findFfiNames fil = ffis)
    (h6' : ffis = [.extCall (ofString "put")])
    (hn : conf.labConf.ffiNames = none)
    (h7 : LabToTarget.encSecList cfg.encode fil = sl)
    (h8 : LabToTarget.removeLabelsLoop conf.labConf.initClock cfg conf.labConf.pos
      conf.labConf.labels ffis sl = some (secs, labs))
    (h9 : decide ((LabToTarget.progToBytes secs).length ≤ 4096) = true)
    (h10 : LabToTarget.getShmemInfo secs conf.labConf.pos [] [] = ([], [])) :
    CompiledOk (compileProgMax conf mc exProg) := by
  unfold compileProgMax
  simp only [hcfg, h0]
  rw [show WordToWord.compile conf.wordToWordConf cfg w0 =
    ((WordToWord.compile conf.wordToWordConf cfg w0).1, w1) from Prod.ext rfl h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [h3]
  unfold Backend.fromStack Backend.fromLab LabToTarget.compile LabToTarget.compileLab
  dsimp only
  rw [h4, h5, h6, hn]
  dsimp only
  unfold LabToTarget.removeLabels
  rw [h7, h8]
  dsimp only
  rw [h10]
  refine ⟨_, _, rfl, of_decide_eq_true h9, ?_, rfl⟩
  simp [h6']

/-! ## The hypotheses -/

/-- The hypotheses of `panToTargetCompileSemanticsRiscV`, `…X64`, `…Arm8` and `…Arm8L3`, in their
order, except for the one on the machine configuration. -/
def CorrectnessHypotheses {S Q σ : Type} (c : Backend.Config) (mc : MachineConfig 64 S Q)
    (pan_code : List (DeclHOL 64)) (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64))
    (c' : Backend.Config) (stack_max : Option Nat) (s : PanSemStateFiniteExact 64 σ)
    (ms : S) (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec 64)
    (ffi : HolFfiState σ) (cbspace data_sp : Nat) (start : MlS) : Prop :=
    compileProgMax c mc pan_code = (some (bytes, bitmaps, c'), stack_max) ∧
    pancakeGoodCodeHOL pan_code = true ∧
    distinctParamsHOL (functionsHOL pan_code) ∧
    ((functionsHOL pan_code).map Prod.fst).Nodup ∧
    s.code = HolFiniteMapExact.empty ∧
    s.locals = HolFiniteMapExact.empty ∧
    s.globals = HolFiniteMapExact.empty ∧
    sizeOfEidsHOL pan_code < 2 ^ 64 ∧
    s.eshapes = HolFiniteMapExact.empty ∧
    (0 : BitVec 64) < mc.target.getReg ms mc.lenReg ∧
    globals_size =
      (let dec_shs := decShapesHOL pan_code
       let struct_ctxt := decsStcnamesHOLExact (width := 64) [] pan_code
       (dec_shs.map (sizeOfShapeWithContextHOL (holThe struct_ctxt))).sum) ∧
    mc.target.getReg ms mc.lenReg < mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.lenReg = s.baseAddr ∧
    globalsAllocatableHOL s pan_code ∧
    heap_len = (mc.target.getReg ms mc.ptr2Reg + -1 * s.baseAddr).toNat / (64 / 8) ∧
    s.topAddr = s.baseAddr + (wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 heap_len -
      BitVec.ofNat 64 (globals_size * 64 / 8) ∧
    globals_size ≤ heap_len ∧
    s.memaddrs = StackRemove.addresses (mc.target.getReg ms mc.lenReg) (heap_len - globals_size) ∧
    holAligned (wordShiftAmount 64 + 1)
      (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg) = true ∧
    adj_ptr2 = mc.target.getReg ms mc.lenReg +
      (wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 StackRemove.maxStackAlloc ∧
    adj_ptr4 = mc.target.getReg ms mc.len2Reg -
      (wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 StackRemove.maxStackAlloc ∧
    adj_ptr2 ≤ mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.ptr2Reg ≤ adj_ptr4 ∧
    (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg).toNat ≤
      (wordSemBytesInWord : BitVec 64).toNat *
        (2 * DataToWord.maxHeapLimit 64 c.dataConf - 1) ∧
    s.ffi = ffi ∧ mc.target.config.bigEndian = s.be ∧
    panInstalled bytes cbspace bitmaps data_sp c'.labConf.ffiNames
      (heapRegs c.stackConf.regNames)
      mc c'.labConf.shmemExtra ms (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs ∧
    start = ofString "main" ∧
    PanSemStateFiniteExact.semanticsDecls s start pan_code ≠ HolBehaviour.fail

/-- The code in the compiler's output. -/
def exBytes (r : Option (List (BitVec 8) × List (BitVec 64) × Backend.Config) × Option Nat) :
    List (BitVec 8) :=
  match r.1 with
  | some (bytes, _) => bytes
  | none => []

section
variable {S Q : Type} {t : HolAsmTarget 64 S Q}
  {setMemPc : (BitVec 64 → BitVec 8) → BitVec 64 → S → S} {ptr len ptr2 len2 : Nat}
  {callee : List Nat} {ms : S}

/-- The program has no globals. -/
theorem exGlobalsAllocatable (bytes : List (BitVec 8)) :
    globalsAllocatableHOL (exS bytes) exProg := by
  refine ⟨by simp [exProg, decsStcnamesHOLExact], ?_, ?_, ?_⟩
  · rintro a ⟨-, h⟩
    exact h
  · intro h
    change StackRemove.addresses 16384 2048 _ at h
    rw [StackRemove.mem_addresses] at h
    obtain ⟨i, hi, h⟩ := h
    change (32768 : BitVec 64) = _ at h
    have h' := congrArg BitVec.toNat h
    have h1 : (StackRemove.bytesInWord 64).toNat = 8 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_mul, h1, BitVec.toNat_ofNat] at h'
    change 32768 = (16384 + _) % _ at h'
    omega
  · change 0 * _ < _
    omega

/-- The hypotheses of the correctness theorem hold together for the example, on any target that
supplies an `ExampleMachine` and compiles the program to `CompiledOk` output. -/
theorem exampleHypotheses {conf : Backend.Config} {bytes : List (BitVec 8)}
    (hb : bytes = exBytes (compileProgMax conf (exMc t setMemPc ptr len ptr2 len2 callee) exProg))
    (hc : CompiledOk (compileProgMax conf (exMc t setMemPc ptr len ptr2 len2 callee) exProg))
    (H : ExampleMachine t setMemPc len ptr2 len2 bytes ms)
    (hregs : heapRegs conf.stackConf.regNames = (len, len2))
    (hheap : 16384 ≤ (wordSemBytesInWord : BitVec 64).toNat *
      (2 * DataToWord.maxHeapLimit 64 conf.dataConf - 1)) :
    ∃ c', CorrectnessHypotheses conf (exMc t setMemPc ptr len ptr2 len2 callee) exProg bytes [4]
      c' (some 2) (exS bytes) ms 0 2048 18424 63496 exFfi 0 0 (ofString "main") := by
  obtain ⟨bytes', c', hr, hL, hf, hs⟩ := hc
  obtain rfl : bytes = bytes' := by rw [hb, hr]; rfl
  refine ⟨c', ?_⟩
  have e1 : (exMc t setMemPc ptr len ptr2 len2 callee).target.getReg ms
    (exMc t setMemPc ptr len ptr2 len2 callee).lenReg = 16384 := H.reg_len
  have e2 : (exMc t setMemPc ptr len ptr2 len2 callee).target.getReg ms
    (exMc t setMemPc ptr len ptr2 len2 callee).ptr2Reg = 32768 := H.reg_ptr2
  have e3 : (exMc t setMemPc ptr len ptr2 len2 callee).target.getReg ms
    (exMc t setMemPc ptr len ptr2 len2 callee).len2Reg = 65536 := H.reg_len2
  unfold CorrectnessHypotheses
  rw [e1, e2, e3, hregs, hf, hs]
  refine ⟨hr, by decide, by simp [exProg, functionsHOL, distinctParamsHOL],
    by simp [exProg, functionsHOL],
    rfl, rfl, rfl, by decide, rfl, by decide, rfl, by decide, rfl, exGlobalsAllocatable bytes,
    (by decide : 2048 = ((32768 : BitVec 64) + -1 * 16384).toNat / (64 / 8)),
    (by decide : (32768 : BitVec 64) = 16384 + wordSemBytesInWord * BitVec.ofNat 64 2048 -
      BitVec.ofNat 64 (0 * 64 / 8)),
    Nat.zero_le _, congrArg (StackRemove.addresses (16384 : BitVec 64)) (Nat.sub_zero 2048).symm,
    (by decide +kernel :
      holAligned (wordShiftAmount 64 + 1) ((32768 : BitVec 64) + -1 * 16384) = true),
    by decide, by decide, by decide, by decide,
    hheap, rfl, H.little, exPanInstalled H hL _, rfl, ?_⟩
  rw [exSourceSemantics]
  exact HolBehaviour.noConfusion

/-- The example's stack bound fits the stack. -/
theorem exStackFits {conf : Backend.Config} {bytes : List (BitVec 8)} (cfg : AsmConfigExact 64)
    (H : ExampleMachine t setMemPc len ptr2 len2 bytes ms)
    (hregs : heapRegs conf.stackConf.regNames = (len, len2))
    (h3 : StackNames.findNameSpt conf.stackConf.regNames 3 = ptr2)
    (h : optionLt (some 2) (some (StackRemove.Proofs.InitLimits.getStackHeapLimit
      (2 * DataToWord.maxHeapLimit 64 conf.dataConf - 1)
      ((16384 : BitVec 64), 32768, 65536)).1) = true) :
    optionLt (some 2) (some (readLimits cfg conf (exMc t setMemPc ptr len ptr2 len2 callee) ms).1)
      = true := by
  obtain ⟨h2, h4⟩ := Prod.mk.inj hregs
  unfold readLimits
  rw [h2, h3, h4]
  simp only [exMc]
  rw [H.reg_len, H.reg_ptr2, H.reg_len2]
  exact h
end

/-- If `terminate success exEvents` is the only possible behaviour, the machine halts
successfully after the one FFI call. -/
theorem exRuns {S Q : Type} {mc : MachineConfig 64 S Q} {ms : S}
    (h : ∀ b, machineSemHOL mc exFfi ms b → b = .terminate .success exEvents) :
    ∃ k ms' ffi', evaluateTargetHOL mc exFfi k ms = (.halt .success, ms', ffi') ∧
      ffi'.ioEvents = exEvents := by
  obtain ⟨b, hb⟩ := machineSemTotal mc exFfi ms
  obtain rfl := h b hb
  exact hb

end Flapjack.Pancake.Proofs.PanToTarget
