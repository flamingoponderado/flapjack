module

public import Flapjack.Pancake.Proofs.PanToTarget.Example
public import Flapjack.Pancake.Proofs.PanToTarget.Arm8Instance

@[expose] public section


/-!
# The ARMv8 correctness theorem on a concrete program

The program of `PanToTarget/Example.lean`, compiled for ARMv8 and run on the closed ARMv8 model.
`arm8HypothesesSatisfiable` shows that the hypotheses of `panToTargetCompileSemanticsArm8` can
hold together, and `arm8ExampleRuns` is what the theorem then says about the machine.

Flapjack-only, like galette's `pan_to_targetProof` examples; HOL has no such example.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.Arm8Config Flapjack.Compiler.Encoders.Arm8

attribute [local cbv_eval] propDecidable_mlString

/-- `s` with the given memory and program counter. -/
def arm8SetMemPc (m : BitVec 64 → BitVec 8) (pc : BitVec 64) (s : Arm8State) : Arm8State :=
  { s with mem := m, pc := pc }

/-- The machine configuration, with the registers that Pancake uses on this target. -/
noncomputable def arm8ExampleMc : MachineConfig 64 Arm8State Arm8Projection :=
  exMc arm8Target arm8SetMemPc 0 1 2 3 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 20000000 in
/-- The compiler's output on the example, computed pass by pass and checked by the kernel. -/
theorem arm8CompiledOk : CompiledOk (compileProgMax
    (Compiler.pancakeBackendConf arm8BackendConfig) arm8ExampleMc exProg) := by
  apply compiledOk_of_passes arm8Config rfl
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
noncomputable def arm8ExampleBytes : List (BitVec 8) := exBytes (compileProgMax
  (Compiler.pancakeBackendConf arm8BackendConfig) arm8ExampleMc exProg)

/-- The initial machine state. -/
noncomputable def arm8ExampleMs : Arm8State where
  regs r := if r = 1 then 16384 else if r = 2 then 32768 else if r = 3 then 65536 else 0
  pc := 4096
  n := false
  z := false
  c := false
  v := false
  mem := exMem arm8ExampleBytes
  memDomain := exProgAddresses
  failed := false

/-- The initial machine state is as `exampleHypotheses` needs it. -/
theorem arm8ExampleMachine : ExampleMachine arm8Target arm8SetMemPc 1 2 3
    arm8ExampleBytes arm8ExampleMs where
  set_ok := by
    intro m p s h hp
    simp only [arm8Target, arm8StateOk, Bool.and_eq_true] at h ⊢
    exact ⟨hp, h.2⟩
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

/-- The hypotheses of `panToTargetCompileSemanticsArm8` hold together. -/
theorem arm8HypothesesSatisfiable : ∃ c', isArm8MachineConfig arm8ExampleMc ∧
    CorrectnessHypotheses (Compiler.pancakeBackendConf arm8BackendConfig) arm8ExampleMc exProg
      arm8ExampleBytes [4] c' (some 2) (exS arm8ExampleBytes) arm8ExampleMs 0 2048 18424 63496
      exFfi 0 0 (ofString "main") := by
  obtain ⟨c', h⟩ := exampleHypotheses rfl arm8CompiledOk arm8ExampleMachine
    (by decide +kernel) (by decide +kernel)
  exact ⟨c', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩

/-- `panToTargetCompileSemanticsArm8` for `CorrectnessHypotheses` and a stack that is large
enough. -/
theorem arm8CompileSemantics_of_hypotheses {σ : Type}
    {mc : MachineConfig 64 Arm8State Arm8Projection}
    {pan_code : List (DeclHOL 64)} {bytes : List (BitVec 8)} {bitmaps : List (BitVec 64)}
    {c' : Backend.Config} {stack_max : Option Nat} {s : PanSemStateFiniteExact 64 σ}
    {ms : Arm8State} {globals_size heap_len : Nat} {adj_ptr2 adj_ptr4 : BitVec 64}
    {ffi : HolFfiState σ} {cbspace data_sp : Nat} {start : MlS}
    (hmc : isArm8MachineConfig mc)
    (h : CorrectnessHypotheses (Compiler.pancakeBackendConf arm8BackendConfig) mc pan_code
      bytes bitmaps c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4
      ffi cbspace data_sp start)
    (hfit : optionLt stack_max (some (readLimits mc.target.config
      (Compiler.pancakeBackendConf arm8BackendConfig) mc ms).1) = true)
    (b : HolBehaviour) (hb : machineSemHOL mc ffi ms b) :
    b = PanSemStateFiniteExact.semanticsDecls s start pan_code := by
  have r := panToTargetCompileSemanticsArm8 mc pan_code bytes bitmaps c' stack_max s ms
    globals_size heap_len adj_ptr2 adj_ptr4 ffi cbspace data_sp start hmc h b hb
  rw [hfit] at r
  exact r

/-- The static stack bound, 2, is below the available stack, so the resource-limit escape of the
correctness theorem does not apply. -/
theorem arm8ExampleStackFits : optionLt (some 2) (some (readLimits arm8ExampleMc.target.config
    (Compiler.pancakeBackendConf arm8BackendConfig) arm8ExampleMc
      arm8ExampleMs).1) = true :=
  exStackFits _ arm8ExampleMachine (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The only behaviour of the machine is the source program's. -/
theorem arm8ExampleBehaviour (b : HolBehaviour)
    (h : machineSemHOL arm8ExampleMc exFfi arm8ExampleMs b) :
    b = .terminate .success exEvents := by
  obtain ⟨c', hmc, hyps⟩ := arm8HypothesesSatisfiable
  rw [← exSourceSemantics arm8ExampleBytes]
  exact arm8CompileSemantics_of_hypotheses hmc hyps arm8ExampleStackFits b h

/-- The compiled program, run on the closed ARMv8 model, halts successfully after one
FFI call, `put` with the byte 72. -/
theorem arm8ExampleRuns : ∃ k ms' ffi',
    evaluateTargetHOL arm8ExampleMc exFfi k arm8ExampleMs = (.halt .success, ms', ffi') ∧
      ffi'.ioEvents = exEvents :=
  exRuns arm8ExampleBehaviour

end Flapjack.Pancake.Proofs.PanToTarget
