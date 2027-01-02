module

public import Flapjack.Pancake.Proofs.PanToTarget.Example
public import Flapjack.Pancake.Proofs.PanToTarget.Arm8L3Instance

@[expose] public section


/-!
# The ARMv8 correctness theorem on a concrete program

The program of `PanToTarget/Example.lean`, compiled for ARMv8 and run on the L3 ARMv8 model.
`arm8L3HypothesesSatisfiable` shows that the hypotheses of `panToTargetCompileSemanticsArm8L3` can
hold together, and `arm8L3ExampleRuns` is what the theorem then says about the machine.

Flapjack-only, like galette's `pan_to_targetProof` examples; HOL has no such example.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.Arm8Config Flapjack.Compiler.Encoders.Arm8.L3
open Flapjack.Compiler.Encoders.Arm8.L3.Target

attribute [local cbv_eval] propDecidable_mlString

/-- `s` with the given memory and program counter. -/
def arm8L3SetMemPc (m : BitVec 64 → BitVec 8) (pc : BitVec 64) (s : arm8_state) : arm8_state :=
  { s with MEM := m, PC := pc }

/-- The machine configuration, with the registers that Pancake uses on this target. -/
noncomputable def arm8L3ExampleMc : MachineConfig 64 arm8_state Arm8L3Projection :=
  exMc arm8TargetL3 arm8L3SetMemPc 0 1 2 3 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 20000000 in
/-- The compiler's output on the example, computed pass by pass and checked by the kernel. -/
theorem arm8L3CompiledOk : CompiledOk (compileProgMax
    (Compiler.pancakeBackendConf arm8BackendConfig) arm8L3ExampleMc exProg) := by
  apply compiledOk_of_passes arm8ConfigL3 rfl
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · rfl
  · rfl
  · (conv => lhs; cbv)
  · apply removeLabelsLoop_done <;> (conv => lhs; cbv)
  · (conv => lhs; cbv)
  · (conv => lhs; cbv)

/-- The compiled code. -/
noncomputable def arm8L3ExampleBytes : List (BitVec 8) := exBytes (compileProgMax
  (Compiler.pancakeBackendConf arm8BackendConfig) arm8L3ExampleMc exProg)

/-- The initial machine state. -/
noncomputable def arm8L3ExampleMs : arm8_state :=
  { (default : arm8_state) with
    MEM := exMem arm8L3ExampleBytes
    PC := 4096
    PSTATE := { (default : ProcState) with EL := 0 }
    SCTLR_EL1 := { (default : SCTLRType) with E0E := false, SA0 := false }
    TCR_EL1 := { (default : TCR_EL1) with TBI0 := false, TBI1 := false }
    exception := .NoException
    REG := fun r =>
      if r = 1 then 16384 else if r = 2 then 32768 else if r = 3 then 65536 else 0 }

/-- The initial machine state is as `exampleHypotheses` needs it. -/
theorem arm8L3ExampleMachine : ExampleMachine arm8TargetL3 arm8L3SetMemPc 1 2 3
    arm8L3ExampleBytes arm8L3ExampleMs where
  set_ok := by
    intro m p s h hp
    have h' := (arm8Ok_iff s).1 h
    exact (arm8Ok_iff _).2 ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1, hp⟩
  set_pc := fun _ _ _ => rfl
  set_byte := fun _ _ _ => rfl
  set_reg := fun _ _ _ => rfl
  little := rfl
  pc_aligned := by decide
  link_ok := by decide
  ptr2_ok := by decide
  ok := by decide +kernel
  pc := rfl
  mem := rfl
  reg_len := rfl
  reg_ptr2 := rfl
  reg_len2 := rfl

/-- The hypotheses of `panToTargetCompileSemanticsArm8L3` hold together. -/
theorem arm8L3HypothesesSatisfiable : ∃ c', isArm8MachineConfigL3 arm8L3ExampleMc ∧
    CorrectnessHypotheses (Compiler.pancakeBackendConf arm8BackendConfig) arm8L3ExampleMc exProg
      arm8L3ExampleBytes [4] c' (some 2) (exS arm8L3ExampleBytes) arm8L3ExampleMs 0 2048 18424 63496
      exFfi 0 0 (ofString "main") := by
  obtain ⟨c', h⟩ := exampleHypotheses rfl arm8L3CompiledOk arm8L3ExampleMachine
    (by decide +kernel) (by decide +kernel)
  exact ⟨c', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩

/-- `panToTargetCompileSemanticsArm8L3` for `CorrectnessHypotheses` and a stack that is large
enough. -/
theorem arm8L3CompileSemantics_of_hypotheses {σ : Type}
    {mc : MachineConfig 64 arm8_state Arm8L3Projection}
    {pan_code : List (DeclHOL 64)} {bytes : List (BitVec 8)} {bitmaps : List (BitVec 64)}
    {c' : Backend.Config} {stack_max : Option Nat} {s : PanSemStateFiniteExact 64 σ}
    {ms : arm8_state} {globals_size heap_len : Nat} {adj_ptr2 adj_ptr4 : BitVec 64}
    {ffi : HolFfiState σ} {cbspace data_sp : Nat} {start : MlS}
    (hmc : isArm8MachineConfigL3 mc)
    (h : CorrectnessHypotheses (Compiler.pancakeBackendConf arm8BackendConfig) mc pan_code
      bytes bitmaps c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4
      ffi cbspace data_sp start)
    (hfit : optionLt stack_max (some (readLimits mc.target.config
      (Compiler.pancakeBackendConf arm8BackendConfig) mc ms).1) = true)
    (b : HolBehaviour) (hb : machineSemHOL mc ffi ms b) :
    b = PanSemStateFiniteExact.semanticsDecls s start pan_code := by
  have r := panToTargetCompileSemanticsArm8L3 mc pan_code bytes bitmaps c' stack_max s ms
    globals_size heap_len adj_ptr2 adj_ptr4 ffi cbspace data_sp start hmc h b hb
  rw [hfit] at r
  exact r

/-- The static stack bound, 2, is below the available stack, so the resource-limit escape of the
correctness theorem does not apply. -/
theorem arm8L3ExampleStackFits : optionLt (some 2) (some (readLimits arm8L3ExampleMc.target.config
    (Compiler.pancakeBackendConf arm8BackendConfig) arm8L3ExampleMc
      arm8L3ExampleMs).1) = true :=
  exStackFits _ arm8L3ExampleMachine (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The only behaviour of the machine is the source program's. -/
theorem arm8L3ExampleBehaviour (b : HolBehaviour)
    (h : machineSemHOL arm8L3ExampleMc exFfi arm8L3ExampleMs b) :
    b = .terminate .success exEvents := by
  obtain ⟨c', hmc, hyps⟩ := arm8L3HypothesesSatisfiable
  rw [← exSourceSemantics arm8L3ExampleBytes]
  exact arm8L3CompileSemantics_of_hypotheses hmc hyps arm8L3ExampleStackFits b h

/-- The compiled program, run on the L3 ARMv8 model, halts successfully after one
FFI call, `put` with the byte 72. -/
theorem arm8L3ExampleRuns : ∃ k ms' ffi',
    evaluateTargetHOL arm8L3ExampleMc exFfi k arm8L3ExampleMs = (.halt .success, ms', ffi') ∧
      ffi'.ioEvents = exEvents :=
  exRuns arm8L3ExampleBehaviour

end Flapjack.Pancake.Proofs.PanToTarget
