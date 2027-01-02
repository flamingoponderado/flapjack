module

public import Flapjack.Compiler.Backend.StackToLab.Proofs.FullMakeInitSemantics
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyResourceLimit

@[expose] public section


/-!
# `pan_to_target_compile_semantics` assembly, stage E (init code)

Intermediate step of the single HOL proof of `pan_to_target_compile_semantics`
(`pan_to_targetProofScript.sml:1756-1916`): taking `full_make_init` apart to expose
the stack initializer `init_code`, and instantiating `stack_removeProof$init_code_thm`
on its source state `s2`.  The premises are the `full_make_init_semantics`
hypotheses (`Assumptions`), which the top proof establishes from its own
hypotheses.  Not a HOL theorem, so untagged.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Backend Flapjack.Compiler.Backend.StackLang
open Flapjack.Compiler.Backend.StackToLab.Proofs.FullMakeInitSemantics
open Flapjack.Compiler.Backend.StackRemove Flapjack.Compiler.Backend.StackRemove.Proofs

/-- Stage E core (HOL lines 1756-1916): for the start state `sst`/`x` of the program,
`init_code` runs on the stack-names state `s2` to a state `t'` from which `x` is built, and
`init_code_thm`'s pointer facts hold with `w2`/`w3`/`w4` the lab state's
`len`/`ptr2`/`len2` registers. -/
theorem panToTargetInitCodeRun {width : Nat} [NeZero width] {C F : Type} {memory : Prop}
    {stackConf : StackToLab.Config} {dataConf : DataToWord.Config} {maxHeap sp : Nat}
    {offset : BitVec width × BitVec width} {bitmaps : List (BitVec width)}
    {code : List (Nat × HolProg width)} {t : Flapjack.Compiler.Backend.LabSem.State width C F}
    {saveRegs : Nat → Bool} {dataSp : Nat}
    {coracle : Nat → C × List (Nat × HolProg width) × List (BitVec width)}
    {sst x : StackSemStateFiniteExact width C F}
    (hA : AssumptionsWith memory stackConf dataConf maxHeap sp offset code t saveRegs coracle)
    (hst : StartResult stackConf dataConf maxHeap sp offset bitmaps code t saveRegs dataSp
      coracle sst x) :
    ∃ (t' : StackSemStateFiniteExact width C F) (w2 w3 w4 : BitVec width),
      x = InitCodeCorrect.setSlots (InitReduce.initReduce (StackToLab.isGenGc dataConf.gcKind)
        stackConf.jump offset sp (sptFromAList (code1 dataConf code)) bitmaps dataSp
        (coracle1 coracle) t') ∧
      t.regs t.lenReg = .word w2 ∧ t.regs t.ptr2Reg = .word w3 ∧
      t.regs t.len2Reg = .word w4 ∧
      holByteAligned w2 = true ∧ holByteAligned w4 = true ∧ w2 < w4 ∧
      (1024 * bytesInWord width).toNat ≤ (w4 - w2).toNat ∧
      t'.regs.lookup (sp + 2) = some (.word w2) ∧
      t'.regs.lookup sp = some (.word (w4 - bytesInWord width)) ∧
      (w2 + BitVec.ofNat width maxStackAlloc * bytesInWord width ≤ w3 ∧
        w3 ≤ w4 - BitVec.ofNat width maxStackAlloc * bytesInWord width ∧
        (-1 * w2 + w3).toNat ≤ maxHeap * (bytesInWord width).toNat ∧
        (bytesInWord width).toNat * maxHeap < 2 ^ width →
        t'.regs.lookup (sp + 1) =
          some (.word ((((w3 + -1 * w2) >>> (wordShiftAmount width + 1)) <<<
            (wordShiftAmount width + 1)) + w2 +
            bytesInWord width * BitVec.ofNat width storeList.length))) ∧
      t'.ffi = (s2 stackConf dataConf maxHeap sp offset code t saveRegs coracle).ffi ∧
      (s2 stackConf dataConf maxHeap sp offset code t saveRegs coracle).shMdomain =
        t'.shMdomain ∧
      SetSep.fun2Set ((s2 stackConf dataConf maxHeap sp offset code t saveRegs coracle).memory,
          fun a => x.mdomain a = true) =
        SetSep.fun2Set (t'.memory, fun a => x.mdomain a = true) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, h3, h2, -, -, hbij⟩ := id hA
  obtain ⟨t', -, hx, ⟨w2, w3, w4, s2r2, a2, t2, s2r4, a4, lt, tsp, bound, s2r3⟩, hsize, hffi, -,
    hsmd, hmem⟩ := hst.result.run
  have hbig := (hsize w2 w4 s2r2 s2r4).2
  have lk : ∀ i, (i = 2 ∨ i = 3 ∨ i = 4) →
      (s2 stackConf dataConf maxHeap sp offset code t saveRegs coracle).regs.lookup i =
        some (t.regs (StackNames.findNameSpt stackConf.regNames i)) :=
    fun i hi => s2_regs_lookup hbij hi
  rw [lk 2 (.inl rfl), h2] at s2r2
  rw [lk 3 (.inr (.inl rfl)), h3] at s2r3
  rw [lk 4 (.inr (.inr rfl)), h4] at s2r4
  exact ⟨t', w2, w3, w4, hx, Option.some.inj s2r2, Option.some.inj s2r3,
    Option.some.inj s2r4, a2, a4, lt, hbig, t2, tsp, bound, hffi, hsmd, hmem⟩

/-- Stage G meets stage E (HOL lines 2311-2335 and 1924-1929): for the lab state's
initial `len`/`ptr2`/`len2` registers `w2`/`w3`/`w4`, under the pointer bounds of
the top theorem's hypotheses, the stack limit `FST (get_stack_heap_limit max_heap
(w2, w3, w4))` is at most the length of the stack of the stack state that
`full_make_init` returns. -/
theorem panToTargetStackLimitLeInitStack {width : Nat} [NeZero width] {C F : Type}
    {memory : Prop}
    {stackConf : StackToLab.Config} {dataConf : DataToWord.Config} {maxHeap sp : Nat}
    {offset : BitVec width × BitVec width} {bitmaps : List (BitVec width)}
    {code : List (Nat × HolProg width)} {t : Flapjack.Compiler.Backend.LabSem.State width C F}
    {saveRegs : Nat → Bool} {dataSp : Nat}
    {coracle : Nat → C × List (Nat × HolProg width) × List (BitVec width)}
    {sst x : StackSemStateFiniteExact width C F} (w2 w3 w4 : BitVec width)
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
    (InitLimits.getStackHeapLimit maxHeap (w2, w3, w4)).1 ≤ sst.stack.length := by
  obtain ⟨t', v2, v3, v4, hx, g2, g3, g4, a2, a4, -, -, tsp2, tsp, tsp1, -⟩ :=
    panToTargetInitCodeRun hA hst
  rw [h2] at g2; rw [h3] at g3; rw [h4] at g4
  cases g2; cases g3; cases g4
  have hgood : goodDimindex width := hA.1
  rw [show sst.stack = x.stack by rw [hst.state]; rfl, hx]
  simp only [InitCodeCorrect.setSlots, InitReduce.initReduce, length_readMem]
  rw [holFapply_of_lookup tsp, holFapply_of_lookup (tsp1 ⟨hlo, hhi, hheap, hheapLt⟩)]
  exact panToTargetStackLimitLeLength hgood maxHeap w2 w3 w4 a2 a4 hlo hhi hheap hheapLt halign

end Flapjack.Pancake.Proofs.PanToTarget
