module

public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyInitCode
public import Flapjack.Compiler.Backend.WordToStack.Proofs.Initialization
public import Flapjack.Pancake.Proofs.PanToTarget.InitHelpers

@[expose] public section


/-!
# `pan_to_target_compile_semantics` assembly, stage E2 (word initial state)

Intermediate steps of the single HOL proof of `pan_to_target_compile_semantics`
(`pan_to_targetProofScript.sml:1916-2102`, used at 2103-2160): facts about the word
initial state `wst = word_to_stack$make_init ... sst ...` built on the stack state of
a successful `full_make_init`, as needed by `pan_to_wordProof$state_rel_imp_semantics`.
Not HOL theorems, so untagged.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Backend Flapjack.Compiler.Backend.StackLang
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend.StackToLab.Proofs.FullMakeInitSemantics
open Flapjack.Compiler.Backend.StackRemove Flapjack.Compiler.Backend.StackRemove.Proofs

section
variable {width : Nat} [NeZero width] {C F : Type}
  {stackConf : StackToLab.Config} {dataConf : DataToWord.Config} {maxHeap sp : Nat}
  {offset : BitVec width × BitVec width} {bitmaps : List (BitVec width)}
  {code : List (Nat × HolProg width)} {t : Flapjack.Compiler.Backend.LabSem.State width C F}
  {saveRegs : Nat → Bool} {dataSp : Nat}
  {coracle : Nat → C × List (Nat × HolProg width) × List (BitVec width)}
  {memory : Prop} {sst x : StackSemStateFiniteExact width C F}

/-- The store of the word initial state built on a successful `full_make_init` (HOL lines
2117-2140): `CurrHeap` holds the lab state's initial `len` register `w2` (the heap base)
and `HeapLength` the heap length of `get_stack_heap_limit`, in bytes. -/
theorem panToTargetWordInitStore {k : Nat} {ac : AsmConfigExact width}
    {wcode : Spt (Nat × WordLangProgHOL (BitVec width))}
    {worac : Nat → (Nat × C) × List (Nat × Nat × WordLangProgHOL (BitVec width))}
    (hA : AssumptionsWith memory stackConf dataConf maxHeap sp offset code t
      saveRegs coracle)
    (hst : StartResult stackConf dataConf maxHeap sp offset
      bitmaps code t saveRegs dataSp coracle sst x) :
    ∃ w2 : BitVec width, t.regs t.lenReg = .word w2 ∧
      (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).store.lookup
          .currHeap = some (.word w2) ∧
      (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).store.lookup
          .heapLength =
        some (.word (BitVec.ofNat width
          (InitLimits.getStackHeapLimit maxHeap
            (InitLimits.readPointers (s2 stackConf dataConf maxHeap sp offset code t saveRegs
              coracle))).2 * bytesInWord width)) := by
  obtain ⟨t', w2, -, -, hx, g2, -, -, -, -, -, -, tsp2, -⟩ := panToTargetInitCodeRun hA hst
  have hs := hst.state
  have hprop := hst.result.prop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hshl, -⟩ := hprop
  refine ⟨w2, g2, ?_, ?_⟩
  · simp only [WordToStack.Native.Initialization.makeInit, HolFiniteMapExact.lookup_eraseEq,
      hs, StackAlloc.makeInit]
    simp only [FDOMSUB_HOL, reduceCtorEq, ite_false]
    rw [hx]
    simp [InitCodeCorrect.setSlots, InitReduce.initReduce, HolFiniteMapExact.lookup_updateListEq, storeList, storeInit,
      FUPDATE_LIST_HOL, FUPDATE_HOL, StackSemRegisterTransfers.storeOfSyntax,
      holFapply_of_lookup tsp2]
  · simp only [WordToStack.Native.Initialization.makeInit, HolFiniteMapExact.lookup_eraseEq,
      hs, StackAlloc.makeInit]
    simp only [FDOMSUB_HOL, reduceCtorEq, ite_false]
    exact hshl.1

open Classical in
/-- The memory domain of the word initial state (HOL lines 1916-2102, "memory domain
done" and the heap-length equation at 2034-2041): for the lab state's initial
`len`/`ptr2`/`len2` registers `w2`/`w3`/`w4` under the pointer bounds of the top
theorem's hypotheses, it is the `(w3 - w2) DIV (dimindex DIV 8)` heap words from `w2`. -/
theorem panToTargetWordInitMdomain {k : Nat} {ac : AsmConfigExact width}
    {wcode : Spt (Nat × WordLangProgHOL (BitVec width))}
    {worac : Nat → (Nat × C) × List (Nat × Nat × WordLangProgHOL (BitVec width))}
    (w2 w3 w4 : BitVec width)
    (hA : AssumptionsWith memory stackConf dataConf maxHeap sp offset code t
      saveRegs coracle)
    (hst : StartResult stackConf dataConf maxHeap sp offset
      bitmaps code t saveRegs dataSp coracle sst x)
    (h2 : t.regs t.lenReg = .word w2) (h3 : t.regs t.ptr2Reg = .word w3)
    (h4 : t.regs t.len2Reg = .word w4)
    (hlo : w2 + BitVec.ofNat width maxStackAlloc * bytesInWord width ≤ w3)
    (hhi : w3 ≤ w4 - BitVec.ofNat width maxStackAlloc * bytesInWord width)
    (hheap : (-1 * w2 + w3).toNat ≤ maxHeap * (bytesInWord width).toNat)
    (hheapLt : (bytesInWord width).toNat * maxHeap < 2 ^ width)
    (halign : holAligned (wordShiftAmount width + 1) (w3 + -1 * w2) = true) :
    ∀ a, (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).mdomain a =
      decide (addresses w2 ((w3 + -1 * w2).toNat / (width / 8)) a) := by
  obtain ⟨t', v2, v3, v4, hx, g2, g3, g4, -, -, hle, hbig, tsp2, -, tsp1, -⟩ :=
    panToTargetInitCodeRun hA hst
  rw [h2] at g2; rw [h3] at g3; rw [h4] at g4
  cases g2; cases g3; cases g4
  have hs := hst.state
  have hgood : goodDimindex width := hA.1
  intro a
  simp only [WordToStack.Native.Initialization.makeInit, hs, StackAlloc.makeInit, hx,
    InitCodeCorrect.setSlots, InitReduce.initReduce]
  rw [holFapply_of_lookup tsp2, holFapply_of_lookup (tsp1 ⟨hlo, hhi, hheap, hheapLt⟩),
    Compiler.Backend.DataToWord.Proofs.Gc.lsrLsl _ _ halign]
  simp only [wordSemTheWord]
  congr 2
  have hneg : -1 * w2 = -w2 := by
    rw [BitVec.neg_mul]; exact congrArg _ (BitVec.one_mul w2)
  have hsimp : w3 + -w2 + w2 + bytesInWord width * BitVec.ofNat width storeList.length - w2 =
      w3 + -w2 + bytesInWord width * BitVec.ofNat width storeList.length := by
    rw [BitVec.add_assoc (w3 + -w2), BitVec.add_comm w2, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  rw [hneg, hsimp]
  have hsl : storeList.length = 48 := by decide
  rw [hsl]
  clear hs hx tsp2 tsp1 halign hheap hheapLt hsimp hneg h2 h3 h4 hst hA
  rw [BitVec.le_def] at hlo hhi
  rw [BitVec.lt_def] at hle
  rcases hgood with h | h <;> subst h <;>
    simp [bytesInWord, maxStackAlloc, BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_neg] at hlo hhi hle hbig ⊢ <;> omega

/-- FFI, endianness, shared-memory domain and memory of the word initial state
(HOL lines 1737-1755 and the "memory shift" of 1916-2102): they are the lab state's,
the memory agreeing on the heap domain because `init_code` leaves it unchanged
there (`init_code_thm`'s `fun2set` conclusion). -/
theorem panToTargetWordInitMemory {k : Nat} {ac : AsmConfigExact width}
    {wcode : Spt (Nat × WordLangProgHOL (BitVec width))}
    {worac : Nat → (Nat × C) × List (Nat × Nat × WordLangProgHOL (BitVec width))}
    (hA : AssumptionsWith memory stackConf dataConf maxHeap sp offset code t
      saveRegs coracle)
    (hst : StartResult stackConf dataConf maxHeap sp offset
      bitmaps code t saveRegs dataSp coracle sst x) :
    (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).ffi = t.ffi ∧
      (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).be = t.be ∧
      (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).shMdomain =
        t.sharedMemDomain ∧
      ∀ a, (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).mdomain a = true →
        (WordToStack.Native.Initialization.makeInit ac k sst wcode worac).memory a =
          t.memory a := by
  obtain ⟨t', -, -, -, hx, -, -, -, -, -, -, -, -, -, -, hffi, hsmd, hmem⟩ :=
    panToTargetInitCodeRun hA hst
  have hs := hst.state
  obtain ⟨-, -, -, -, -, hm2, -, -, hf2⟩ := s2_fields (stackConf := stackConf)
    (dataConf := dataConf) (maxHeap := maxHeap) (sp := sp) (offset := offset) (code := code)
    (t := t) (saveRegs := saveRegs) (coracle := coracle)
  have hsh : (s2 stackConf dataConf maxHeap sp offset code t saveRegs coracle).shMdomain =
      t.sharedMemDomain := by
    simp [s2, s3, StackNames.makeInit, StackToLab.Proofs.MakeInit.makeInit]
  have hsbe : sst.be = t.be := by rw [hs]; exact hst.be
  have hagree : ∀ a, x.mdomain a = true → t'.memory a = t.memory a := by
    intro a ha
    have hin := (SetSep.fun2SetThm (s2 stackConf dataConf maxHeap sp offset code t saveRegs
      coracle).memory (fun a => x.mdomain a = true) a (t.memory a)).2 ⟨by rw [hm2], ha⟩
    rw [hmem] at hin
    exact ((SetSep.fun2SetThm _ _ _ _).1 hin).1
  have hx1 : x.ffi = t'.ffi ∧ x.shMdomain = t'.shMdomain ∧ x.memory = t'.memory := by
    rw [hx]; exact ⟨rfl, rfl, rfl⟩
  simp only [WordToStack.Native.Initialization.makeInit, hsbe]
  simp only [hs, StackAlloc.makeInit]
  refine ⟨?_, trivial, ?_, fun a ha => ?_⟩
  · rw [hx1.1, hffi, hf2]
  · rw [hx1.2.1, ← hsmd, hsh]
  · rw [hx1.2.2]; exact hagree a ha

end

end Flapjack.Pancake.Proofs.PanToTarget
