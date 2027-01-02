module

public import Flapjack.Pancake.Proofs.PanToTarget.Example
public import Flapjack.Pancake.Proofs.PanToTarget.X64Instance

@[expose] public section


/-!
# The x86-64 correctness theorem on a concrete program

The program of `PanToTarget/Example.lean`, compiled for x86-64 and run on the closed x86-64 model.
`x64HypothesesSatisfiable` shows that the hypotheses of `panToTargetCompileSemanticsX64` can
hold together, and `x64ExampleRuns` is what the theorem then says about the machine.

Flapjack-only, like galette's `pan_to_targetProof` examples; HOL has no such example.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.X64Config Flapjack.Compiler.Encoders.X64

attribute [local cbv_eval] propDecidable_mlString

/-- `s` with the given memory and program counter. -/
def x64SetMemPc (m : BitVec 64 → BitVec 8) (pc : BitVec 64) (s : X64State) : X64State :=
  { s with mem := m, pc := pc }

/-- The machine configuration, with the registers that Pancake uses on this target. -/
noncomputable def x64ExampleMc : MachineConfig 64 X64State X64Projection :=
  exMc x64Target x64SetMemPc 7 6 2 1 [12, 13, 14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 20000000 in
/-- The compiler's output on the example, computed pass by pass and checked by the kernel. -/
theorem x64CompiledOk : CompiledOk (compileProgMax
    (Compiler.pancakeBackendConf x64BackendConfig) x64ExampleMc exProg) := by
  apply compiledOk_of_passes x64Config rfl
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
noncomputable def x64ExampleBytes : List (BitVec 8) := exBytes (compileProgMax
  (Compiler.pancakeBackendConf x64BackendConfig) x64ExampleMc exProg)

/-- The initial machine state. -/
noncomputable def x64ExampleMs : X64State where
  regs r := if r = 6 then 16384 else if r = 2 then 32768 else if r = 1 then 65536 else 0
  pc := 4096
  flags := default
  mem := exMem x64ExampleBytes
  memDomain := exProgAddresses
  xmm _ := 0
  failed := false

/-- The initial machine state is as `exampleHypotheses` needs it. -/
theorem x64ExampleMachine : ExampleMachine x64Target x64SetMemPc 6 2 1
    x64ExampleBytes x64ExampleMs where
  set_ok := fun _ _ _ h _ => h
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

/-- The hypotheses of `panToTargetCompileSemanticsX64` hold together. -/
theorem x64HypothesesSatisfiable : ∃ c', isX64MachineConfig x64ExampleMc ∧
    CorrectnessHypotheses (Compiler.pancakeBackendConf x64BackendConfig) x64ExampleMc exProg
      x64ExampleBytes [4] c' (some 2) (exS x64ExampleBytes) x64ExampleMs 0 2048 18424 63496
      exFfi 0 0 (ofString "main") := by
  obtain ⟨c', h⟩ := exampleHypotheses rfl x64CompiledOk x64ExampleMachine
    (by decide +kernel) (by decide +kernel)
  exact ⟨c', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩

/-- `panToTargetCompileSemanticsX64` for `CorrectnessHypotheses` and a stack that is large
enough. -/
theorem x64CompileSemantics_of_hypotheses {σ : Type}
    {mc : MachineConfig 64 X64State X64Projection}
    {pan_code : List (DeclHOL 64)} {bytes : List (BitVec 8)} {bitmaps : List (BitVec 64)}
    {c' : Backend.Config} {stack_max : Option Nat} {s : PanSemStateFiniteExact 64 σ}
    {ms : X64State} {globals_size heap_len : Nat} {adj_ptr2 adj_ptr4 : BitVec 64}
    {ffi : HolFfiState σ} {cbspace data_sp : Nat} {start : MlS}
    (hmc : isX64MachineConfig mc)
    (h : CorrectnessHypotheses (Compiler.pancakeBackendConf x64BackendConfig) mc pan_code
      bytes bitmaps c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4
      ffi cbspace data_sp start)
    (hfit : optionLt stack_max (some (readLimits mc.target.config
      (Compiler.pancakeBackendConf x64BackendConfig) mc ms).1) = true)
    (b : HolBehaviour) (hb : machineSemHOL mc ffi ms b) :
    b = PanSemStateFiniteExact.semanticsDecls s start pan_code := by
  have r := panToTargetCompileSemanticsX64 mc pan_code bytes bitmaps c' stack_max s ms
    globals_size heap_len adj_ptr2 adj_ptr4 ffi cbspace data_sp start hmc h b hb
  rw [hfit] at r
  exact r

/-- The static stack bound, 2, is below the available stack, so the resource-limit escape of the
correctness theorem does not apply. -/
theorem x64ExampleStackFits : optionLt (some 2) (some (readLimits x64ExampleMc.target.config
    (Compiler.pancakeBackendConf x64BackendConfig) x64ExampleMc
      x64ExampleMs).1) = true :=
  exStackFits _ x64ExampleMachine (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The only behaviour of the machine is the source program's. -/
theorem x64ExampleBehaviour (b : HolBehaviour)
    (h : machineSemHOL x64ExampleMc exFfi x64ExampleMs b) :
    b = .terminate .success exEvents := by
  obtain ⟨c', hmc, hyps⟩ := x64HypothesesSatisfiable
  rw [← exSourceSemantics x64ExampleBytes]
  exact x64CompileSemantics_of_hypotheses hmc hyps x64ExampleStackFits b h

/-- The compiled program, run on the closed x86-64 model, halts successfully after one
FFI call, `put` with the byte 72. -/
theorem x64ExampleRuns : ∃ k ms' ffi',
    evaluateTargetHOL x64ExampleMc exFfi k x64ExampleMs = (.halt .success, ms', ffi') ∧
      ffi'.ioEvents = exEvents :=
  exRuns x64ExampleBehaviour

end Flapjack.Pancake.Proofs.PanToTarget
