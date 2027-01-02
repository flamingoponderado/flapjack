module

public import Flapjack.Pancake.PanToTarget.SourcePremises
public import Flapjack.Pancake.PanToTarget.MainFirstSemantics
public import Flapjack.Pancake.Proofs.PanToTarget.CompileSemanticsWords

@[expose] public section

/-!
# Soundness of the source-premise check

If `failedSourcePremises` is empty for a program, then the premises of
`panToTargetCompileSemantics` that concern only the program hold, for the program as the compiler
orders it (`mainFirstHOL`). `CheckedSourceCorrectness` is what remains of the correctness theorem
for a driver run on such a program. Flapjack-only; no HOL original.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Pancake.PanLang Flapjack.Pancake.PanToTarget
open Flapjack.Basis.Pure.MlString Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof

variable {width : Nat} [NeZero width]

/-- A function entry comes from a function declaration of the same name. -/
theorem exists_function_of_mem_functionsHOL {program : List (DeclHOL width)}
    {entry : MlS × List (MlS × ShapeHOL) × ProgHOL width × ShapeHOL}
    (h : entry ∈ functionsHOL program) :
    ∃ fi : FunDeclHOL width, .function fi ∈ program ∧ fi.name = entry.1 := by
  induction program with
  | nil => simp [functionsHOL] at h
  | cons d ds ih =>
    cases d <;> simp only [functionsHOL, List.mem_cons] at h
    case function fi =>
      rcases h with rfl | h
      · exact ⟨fi, by simp, rfl⟩
      · obtain ⟨fi', h', e⟩ := ih h; exact ⟨fi', by simp [h'], e⟩
    all_goals obtain ⟨fi', h', e⟩ := ih h; exact ⟨fi', by simp [h'], e⟩

/-- The check for `Panop` arguments is `goodPanopsHOL`. -/
theorem binaryPanopsDecl_eq : binaryPanopsDecl (width := width) = goodPanopsHOL := by
  have h : binaryPanopsDecl.binary (width := width) = panopArityTwoHOL := by
    funext e; cases e <;> rfl
  funext d; cases d <;> simp [binaryPanopsDecl, goodPanopsHOL, h]

/-- The premises about the source program hold when `failedSourcePremises` is empty. -/
theorem sourcePremises_of_check {program : List (DeclHOL width)}
    (h : failedSourcePremises program = []) :
    (∃ fi : FunDeclHOL width, .function fi ∈ program ∧ fi.name = ofString "main") ∧
    pancakeGoodCodeHOL (mainFirstHOL program) = true ∧
    distinctParamsHOL (functionsHOL (mainFirstHOL program)) ∧
    ((functionsHOL (mainFirstHOL program)).map Prod.fst).Nodup ∧
    sizeOfEidsHOL (mainFirstHOL program) < 2 ^ 64 := by
  have all : ∀ premise : SourcePremise, premise.holds program = true := by
    intro premise
    have := List.filter_eq_nil_iff.mp h premise (by cases premise <;> simp)
    simpa using this
  have hasMain : ∃ fi : FunDeclHOL width, .function fi ∈ program ∧ fi.name = ofString "main" := by
    obtain ⟨entry, member, named⟩ := List.any_eq_true.mp (all .hasMain)
    obtain ⟨fi, member', e⟩ := exists_function_of_mem_functionsHOL member
    exact ⟨fi, member', e.trans (of_decide_eq_true named)⟩
  have perm : (mainFirstHOL program).Perm program := by
    obtain ⟨before, fi, rest, rfl, -, e⟩ := mainFirstHOL_of_main program hasMain
    rw [e]; exact List.perm_middle.symm
  have permFunctions : (functionsHOL (mainFirstHOL program)).Perm (functionsHOL program) := by
    obtain ⟨before, fi, rest, rfl, -, e⟩ := mainFirstHOL_of_main program hasMain
    rw [e]
    simp only [functionsHOL, functionsHOL_append]
    exact List.perm_middle.symm
  refine ⟨hasMain, ?_, ?_, ?_, ?_⟩
  · rw [pancakeGoodCodeHOL, perm.all_eq, ← binaryPanopsDecl_eq]
    exact all .binaryPanops
  · intro entry member
    have := List.all_eq_true.mp (all .distinctParams) entry (permFunctions.mem_iff.mp member)
    exact List.Pairwise.of_map Prod.fst (fun _ _ ne e => ne (congrArg Prod.fst e))
      (of_decide_eq_true this)
  · exact (permFunctions.map Prod.fst).nodup_iff.mpr (of_decide_eq_true (all .distinctFunctions))
  · rw [sizeOfEidsHOL, (perm.filter _).length_eq]
    exact of_decide_eq_true (all .exceptionCount)

/-- The correctness of a driver run on a program that passes `failedSourcePremises`: the
conclusion of the drivers' correctness theorems, `NativeRiscVCorrectness` and
`NativeX64Correctness`, without their premises on the source program (`main`, `pancake_good_code`,
distinct parameters and function names, the number of exceptions). `parsed` is the source program
and `declarations` the program as compiled. What remains is about the machine, the memory layout,
the installation and the FFI, and that the source program does not fail. -/
def CheckedSourceCorrectness {S Q : Type} (isConfig : MachineConfig 64 S Q → Prop)
    (conf : Backend.Config) (parsed declarations : List (DeclHOL 64))
    (artifact : Option (List (BitVec 8) × List (BitVec 64) × Backend.Config))
    (bound : Option Nat) : Prop :=
  ∀ {σ : Type} (mc : MachineConfig 64 S Q)
    (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64))
    (c' : Backend.Config) (stack_max : Option Nat) (s : PanSemStateFiniteExact 64 σ)
    (ms : S) (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec 64)
    (ffi : HolFfiState σ) (cbspace data_sp : Nat) (start : MlS),
    isConfig mc →
    artifact = some (bytes, bitmaps, c') ∧
    stack_max = bound ∧
    s.code = HolFiniteMapExact.empty ∧
    s.locals = HolFiniteMapExact.empty ∧
    s.globals = HolFiniteMapExact.empty ∧
    s.eshapes = HolFiniteMapExact.empty ∧
    (0 : BitVec 64) < mc.target.getReg ms mc.lenReg ∧
    globals_size =
      (let dec_shs := decShapesHOL declarations
       let struct_ctxt := decsStcnamesHOLExact (width := 64) [] declarations
       (dec_shs.map (sizeOfShapeWithContextHOL (holThe struct_ctxt))).sum) ∧
    mc.target.getReg ms mc.lenReg < mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.lenReg = s.baseAddr ∧
    globalsAllocatableHOL s declarations ∧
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
        (2 * DataToWord.maxHeapLimit 64 conf.dataConf - 1) ∧
    s.ffi = ffi ∧ mc.target.config.bigEndian = s.be ∧
    panInstalledWords bytes cbspace bitmaps data_sp c'.labConf.ffiNames
      (heapRegs conf.stackConf.regNames)
      mc c'.labConf.shmemExtra ms (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs ∧
    start = ofString "main" ∧
    PanSemStateFiniteExact.semanticsDecls s start parsed ≠ HolBehaviour.fail →
    ∀ b, machineSemHOL mc ffi ms b →
      extendWithResourceLimitPrimeHOL
        (optionLt stack_max (some (readLimits mc.target.config conf mc ms).1))
        (fun b' => b' = PanSemStateFiniteExact.semanticsDecls s start parsed) b

end Flapjack.Pancake.Proofs.PanToTarget
