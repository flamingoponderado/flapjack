module

public import Flapjack.Compiler.Backend.WordToStack.NativeTopCompile
public import Flapjack.Compiler.Backend.StackProps.NoBitmaps
public import Flapjack.Pancake.Proofs.WordConvs.SlotsOk

@[expose] public section

/-!
# `word_to_stack` keeps programs free of the bitmaps and the buffers

Flapjack-only: CakeML has no such theorem. If a WordLang program does not use the bitmaps and
the buffers (`slotsOk`) and does not allocate, install code or mention the code address `stub`
(`noStubTest`), then its StackLang code satisfies `noBitmaps stub`. The proofs follow those of
`no_install` in `word_to_stackProof`. It is used for `panToTargetCompileSemanticsWords`.
-/

namespace Flapjack.Compiler.Backend.WordToStack.Native

open Flapjack Flapjack.Compiler.Backend.StackLang Flapjack.WordConvs
open Flapjack.Compiler.Backend.StackProps Flapjack.StackSemStateOps
open Flapjack.StackSemEvaluate Flapjack.StackSemRegisterTransfers
open Flapjack.Compiler.Encoders.Asm

variable {width : Nat} [NeZero width]

theorem isBitmapSlot_storeNameOfWord (name : WordStoreHOL) :
    isBitmapSlot (storeOfSyntax (storeNameOfWord name)) = isBitmapSlot name := by
  cases name <;> rfl

theorem wMove_noBitmaps (stub : Nat) (xs : List (Nat × Nat)) (kf : Nat × Nat × Nat) :
    noBitmaps stub (wMoveNative xs kf : HolProg width) := by
  have single (xy : Sum Nat Nat × Sum Nat Nat) :
      noBitmaps stub (wMoveSingleNative (width := width) xy kf) := by
    rcases xy with ⟨x, y⟩
    cases x <;> cases y <;> simp [wMoveSingleNative, noBitmaps]
  have aux (ys : List (Sum Nat Nat × Sum Nat Nat)) :
      noBitmaps stub (wMoveAuxNative ys kf : HolProg width) := by
    induction ys with
    | nil => simp [wMoveAuxNative, noBitmaps]
    | cons xy ys ih =>
      cases ys with
      | nil => exact single xy
      | cons y ys => simpa only [wMoveAuxNative, noBitmaps] using ⟨single xy, ih⟩
  exact aux _

theorem wStackLoad_noBitmaps (stub : Nat) (ls : List (Nat × Nat)) (prog : HolProg width) :
    noBitmaps stub (wStackLoadNative ls prog) ↔ noBitmaps stub prog := by
  induction ls with
  | nil => rfl
  | cons pair ls ih => simp [wStackLoadNative, noBitmaps, ih]

theorem wRegWrite1_noBitmaps (stub : Nat) (prog : Nat → HolProg width) (r : Nat)
    (kf : Nat × Nat × Nat) (h : ∀ reg, noBitmaps stub (prog reg)) :
    noBitmaps stub (wRegWrite1Native prog r kf) := by
  simp only [wRegWrite1Native]
  split <;> simp [noBitmaps, h]

theorem wRegWrite2_noBitmaps (stub : Nat) (prog : Nat → HolProg width) (r : Nat)
    (kf : Nat × Nat × Nat) (h : ∀ reg, noBitmaps stub (prog reg)) :
    noBitmaps stub (wRegWrite2Native prog r kf) := by
  simp only [wRegWrite2Native]
  split <;> simp [noBitmaps, h]

theorem wLive_noBitmaps (stub : Nat) (live : Spt Unit × Spt Unit)
    (bs : AppList (BitVec width) × Nat) (kf : Nat × Nat × Nat) :
    noBitmaps stub (wLiveNative live bs kf).1 := by
  simp only [wLiveNative]
  split <;> simp [noBitmaps]

theorem stackMove_noBitmaps (stub n start offset i : Nat) (p : HolProg width) :
    noBitmaps stub (stackMoveNative n start offset i p) ↔ noBitmaps stub p := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [stackMoveNative, noBitmaps, ih]

theorem seqStackFree_noBitmaps (stub n : Nat) (p : HolProg width) :
    noBitmaps stub (seqStackFreeNative n p) ↔ noBitmaps stub p := by
  simp only [seqStackFreeNative]
  split <;> simp [noBitmaps]

theorem copyRet_noBitmaps {β γ : Type} (stub : Nat) (perf b : Bool) (kf : Nat × Nat × γ)
    (vs : List β) (kont : HolProg width) :
    noBitmaps stub (copyRetNative perf b kf vs kont) ↔ noBitmaps stub kont := by
  have aux (k f n : Nat) : noBitmaps stub (copyRetAuxNative k f n : HolProg width) := by
    induction n with
    | zero => simp [copyRetAuxNative, noBitmaps]
    | succ n ih => simp [copyRetAuxNative, listSeq, noBitmaps, ih]
  simp only [copyRetNative]
  split
  · rfl
  · simp only [noBitmaps, aux, true_and, seqStackFree_noBitmaps]

theorem wInst_noBitmaps (stub : Nat) (instruction : HolInst width) (frame : Nat × Nat × Nat) :
    noBitmaps stub (wInstNative instruction frame) := by
  have write1 (g : Nat → HolInst width) (r : Nat) :
      noBitmaps stub (wRegWrite1Native (fun reg => .inst (g reg)) r frame) :=
    wRegWrite1_noBitmaps stub _ r frame (fun _ => by simp [noBitmaps])
  have write21 (g : Nat → Nat → HolInst width) (r1 r2 : Nat) :
      noBitmaps stub (wRegWrite2Native
        (fun reg2 => wRegWrite1Native (fun reg1 => .inst (g reg1 reg2)) r1 frame) r2 frame) :=
    wRegWrite2_noBitmaps stub _ r2 frame (fun reg2 => write1 (fun reg1 => g reg1 reg2) r1)
  cases instruction with
  | arith a =>
    rcases a with ⟨op, d, s, ri | ri⟩ | ⟨op, d, s, ri | ri⟩ | _ | _ | _ | _ | _ | _
    all_goals simp [wInstNative, wStackLoad_noBitmaps, write1, noBitmaps]
  | mem op d addr =>
    cases addr
    cases op <;> simp [wInstNative, wStackLoad_noBitmaps, write1, noBitmaps]
  | fp f =>
    cases f
    all_goals
      by_cases hw : width = 64
      all_goals simp [wInstNative, hw, wStackLoad_noBitmaps, write1, write21, noBitmaps]
  | skip => simp [wInstNative, noBitmaps]
  | const n c => simp [wInstNative, write1]

theorem wShareInst_noBitmaps (stub : Nat) (op : HolMemop) (v : Nat) (addr : HolAddr width)
    (frame : Nat × Nat × Nat) : noBitmaps stub (wShareInstNative op v addr frame) := by
  cases addr
  cases op <;> simp only [wShareInstNative, wStackLoad_noBitmaps]
  all_goals first
    | exact wRegWrite1_noBitmaps stub _ _ _ (fun _ => by simp [noBitmaps])
    | simp [noBitmaps]

theorem callDest_noBitmaps (stub : Nat) (hraise : Flapjack.raiseStubLocation ≠ stub)
    (dest : Option Nat) (args : List Nat) (frame : Nat × Nat × Nat) (hdest : dest ≠ some stub) :
    noBitmaps stub (callDestNative (width := width) dest args frame).1 ∧
      (callDestNative (width := width) dest args frame).2 ≠ .inl stub := by
  cases dest with
  | some d => simpa [callDestNative, noBitmaps] using hdest
  | none =>
    simp only [callDestNative]
    split <;> simp [wStackLoad_noBitmaps, noBitmaps, hraise]

/-- `word_to_stack$comp` of a program that does not use the bitmaps and the buffers. -/
theorem comp_noBitmaps (stub : Nat) (hraise : Flapjack.raiseStubLocation ≠ stub)
    (conf : AsmConfigExact width) (program : WordLangProgHOL (BitVec width))
    (bs : AppList (BitVec width) × Nat) (frame : Nat × Nat × Nat)
    (hs : slotsOk program = true) (hc : notCreatedSubprogsHOL (noStubTest stub) program = true)
    (hl : ∀ q ∈ extractLabels program, q.2 ≠ 0) :
    noBitmaps stub (compNative conf false program bs frame).1 := by
  cases program with
  | inst i => simp only [compNative]; exact wInst_noBitmaps stub _ frame
  | move priority moves => simp only [compNative]; exact wMove_noBitmaps stub _ frame
  | get destination name =>
    simp only [slotsOk, Bool.not_eq_true'] at hs
    simp only [compNative]
    exact wRegWrite1_noBitmaps stub _ _ _ fun _ => by
      rw [noBitmaps, isBitmapSlot_storeNameOfWord]; exact hs
  | locValue destination name =>
    simp only [notCreatedSubprogsHOL, noStubTest, bne_iff_ne, ne_eq] at hc
    simp only [compNative]
    exact wRegWrite1_noBitmaps stub _ _ _ fun _ => by rw [noBitmaps]; exact fun h => hc h.1
  | opCurrHeap operator destination source =>
    simp only [compNative, wStackLoad_noBitmaps]
    exact wRegWrite1_noBitmaps stub _ _ _ fun _ => by simp [noBitmaps]
  | set name exp =>
    simp only [slotsOk, Bool.and_eq_true, Bool.not_eq_true'] at hs
    have h := (isBitmapSlot_storeNameOfWord name).trans hs.1
    cases name <;> cases exp <;> simp only [compNative]
    all_goals first
      | (rw [wStackLoad_noBitmaps, noBitmaps]; exact h)
      | simp [noBitmaps]
  | install _ _ _ _ _ => simp [notCreatedSubprogsHOL, noStubTest] at hc
  | alloc _ _ => simp [notCreatedSubprogsHOL, noStubTest] at hc
  | storeConsts _ _ _ _ _ | codeBufferWrite _ _ | dataBufferWrite _ _ => simp [slotsOk] at hs
  | shareInst operator name address =>
    simp only [compNative]
    split
    · simp [noBitmaps]
    · exact wShareInst_noBitmaps stub _ _ _ frame
  | mustTerminate body =>
    simp only [slotsOk] at hs
    simp only [notCreatedSubprogsHOL, Bool.and_eq_true] at hc
    simp only [extractLabels] at hl
    simp only [compNative]
    exact comp_noBitmaps stub hraise conf body bs frame hs hc.2 hl
  | loop liveIn body liveOut =>
    simp only [slotsOk] at hs
    simp only [notCreatedSubprogsHOL] at hc
    simp only [extractLabels] at hl
    simp only [compNative, noBitmaps]
    exact comp_noBitmaps stub hraise conf body bs frame hs hc hl
  | seq first second =>
    simp only [slotsOk, Bool.and_eq_true] at hs
    simp only [notCreatedSubprogsHOL, Bool.and_eq_true] at hc
    simp only [extractLabels, List.forall_mem_append] at hl
    simp only [compNative, noBitmaps]
    exact ⟨comp_noBitmaps stub hraise conf first _ frame hs.1 hc.1 hl.1,
      comp_noBitmaps stub hraise conf second _ frame hs.2 hc.2 hl.2⟩
  | ite cmp reg ri first second =>
    simp only [slotsOk, Bool.and_eq_true] at hs
    simp only [notCreatedSubprogsHOL, Bool.and_eq_true] at hc
    simp only [extractLabels, List.forall_mem_append] at hl
    have h1 := fun b => comp_noBitmaps stub hraise conf first b frame hs.1 hc.1 hl.1
    have h2 := fun b => comp_noBitmaps stub hraise conf second b frame hs.2 hc.2 hl.2
    simp only [compNative]
    split
    · simp [wStackLoad_noBitmaps, noBitmaps, h1, h2]
    · split <;> simp [wStackLoad_noBitmaps, noBitmaps, h1, h2]
  | call returns destination args handler =>
    have hdest : destination ≠ some stub := by
      rcases returns with _ | ⟨_, _, _, _, _⟩ <;> rcases handler with _ | ⟨_, _, _, _⟩ <;>
        simp only [notCreatedSubprogsHOL, noStubTest, Bool.and_eq_true, bne_iff_ne] at hc <;>
        tauto
    have hd := callDest_noBitmaps (width := width) stub hraise destination args frame hdest
    cases returns with
    | none =>
      simp only [compNative, noBitmaps, seqStackFree_noBitmaps]
      exact ⟨hd.1, hd.2, trivial, trivial⟩
    | some record =>
      match hRet : record with
      | (values, live, retCode, label1, label2) =>
      cases handler with
      | none =>
        simp only [slotsOk, Bool.and_true] at hs
        simp only [notCreatedSubprogsHOL, Bool.and_eq_true] at hc
        simp only [extractLabels, List.forall_mem_append, List.forall_mem_cons] at hl
        have h1 := fun b => comp_noBitmaps stub hraise conf retCode b frame hs hc.1.2 hl.2
        have hl2 : label2 ≠ 0 := hl.1.1
        simp [compNative, noBitmaps, stackArgsNative, stackMove_noBitmaps,
          copyRet_noBitmaps, wLive_noBitmaps, hd.1, hd.2, h1, hl2]
      | some record =>
        match hHandler : record with
        | (handleValue, handleCode, handleLabel1, handleLabel2) =>
        simp only [slotsOk, Bool.and_eq_true] at hs
        simp only [notCreatedSubprogsHOL, Bool.and_eq_true] at hc
        simp only [extractLabels, List.forall_mem_append, List.forall_mem_cons] at hl
        have h1 := fun b => comp_noBitmaps stub hraise conf retCode b frame hs.1 hc.1.2 hl.1.2
        have h2 := fun b => comp_noBitmaps stub hraise conf handleCode b frame hs.2 hc.2.2 hl.2
        have hl2 : label2 ≠ 0 := hl.1.1.1
        have hh2 : handleLabel2 ≠ 0 := hl.1.1.2.1
        simp [compNative, noBitmaps, stackArgsNative, stackHandlerArgsNative,
          pushHandlerNative, popHandlerNative, stackMove_noBitmaps, copyRet_noBitmaps,
          wLive_noBitmaps, storeOfSyntax, isBitmapSlot, hd.1, hd.2, h1, h2, hl2, hh2]
  | raise _ => simp [compNative, noBitmaps, hraise]
  | «return» _ _ => simp [compNative, wStackLoad_noBitmaps, seqStackFree_noBitmaps, noBitmaps]
  | skip | assign _ _ | store _ _ | «break» _ | «continue» _ | tick | ffi _ _ _ _ _ _ =>
    simp [compNative, noBitmaps]
termination_by sizeOf program
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

/-- `word_to_stack$compile_word_to_stack` of programs that do not use the bitmaps. -/
theorem compileWordToStack_noBitmaps {β : Type} (stub : Nat)
    (hraise : Flapjack.raiseStubLocation ≠ stub) (conf : AsmConfigExact width) (k : Nat) :
    ∀ (programs : List (β × Nat × WordLangProgHOL (BitVec width)))
      (bitmaps : AppList (BitVec width) × Nat),
      (∀ row ∈ programs, slotsOk row.2.2 = true ∧
        notCreatedSubprogsHOL (noStubTest stub) row.2.2 = true ∧
        ∀ q ∈ extractLabels row.2.2, q.2 ≠ 0) →
      ∀ row ∈ (compileWordToStackNative conf false k programs bitmaps).1, noBitmaps stub row.2
  | [], _, _ => by simp [compileWordToStackNative]
  | (name, arity, program) :: programs, bitmaps, h => by
      obtain ⟨⟨h1, h2, h3⟩, htail⟩ := List.forall_mem_cons.mp h
      simp only [compileWordToStackNative, List.forall_mem_cons]
      refine ⟨?_, compileWordToStack_noBitmaps stub hraise conf k programs _ htail⟩
      simp only [compileProgNative, noBitmaps, true_and]
      exact comp_noBitmaps stub hraise conf program _ _ h1 h2 h3

end Flapjack.Compiler.Backend.WordToStack.Native
