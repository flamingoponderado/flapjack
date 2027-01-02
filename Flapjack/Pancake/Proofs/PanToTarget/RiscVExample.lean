module

public import Flapjack.Pancake.Proofs.PanToTarget.Example
public import Flapjack.Pancake.Proofs.PanToTarget.RiscVInstance

@[expose] public section


/-!
# The RISC-V correctness theorem on a concrete program

The program of `PanToTarget/Example.lean`, compiled for RISC-V and run on the L3 RISC-V model.
`riscvHypothesesSatisfiable` shows that the hypotheses of `panToTargetCompileSemanticsRiscV` can
hold together, and `riscvExampleRuns` is what the theorem then says about the machine.

Flapjack-only, like galette's `pan_to_targetProof` examples; HOL has no such example.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.RiscVConfig Flapjack.Compiler.Encoders.RiscV.Target

attribute [local cbv_eval] propDecidable_mlString

/-- `s` with the given memory and program counter. -/
def riscvSetMemPc (m : BitVec 64 → BitVec 8) (pc : BitVec 64) (s : RiscV.L3.riscv_state) :
    RiscV.L3.riscv_state := { s with MEM8 := m, c_PC := fun _ => pc }

/-- The machine configuration, with the registers that Pancake uses on this target. -/
noncomputable def riscvExampleMc : MachineConfig 64 RiscV.L3.riscv_state RiscVProjection :=
  exMc riscvTarget riscvSetMemPc 10 11 12 13 [24, 25, 26]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 20000000 in
/-- The compiler's output on the example, computed pass by pass and checked by the kernel. -/
theorem riscvCompiledOk : CompiledOk (compileProgMax
    (Compiler.pancakeBackendConf riscvBackendConfig) riscvExampleMc exProg) := by
  apply compiledOk_of_passes riscvConfig rfl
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
noncomputable def riscvExampleBytes : List (BitVec 8) := exBytes (compileProgMax
  (Compiler.pancakeBackendConf riscvBackendConfig) riscvExampleMc exProg)

/-- The initial machine state. -/
noncomputable def riscvExampleMs : RiscV.L3.riscv_state :=
  { (default : RiscV.L3.riscv_state) with
    MEM8 := exMem riscvExampleBytes
    c_PC := fun _ => 4096
    c_MCSR := fun _ => { (default : RiscV.L3.MachineCSR) with
      mstatus := { (default : RiscV.L3.mstatus) with VM := 0 }
      mcpuid := { (default : RiscV.L3.mcpuid) with ArchBase := 2 } }
    c_NextFetch := fun _ => none
    exception := .NoException
    c_gpr := fun _ r =>
      if r = 11 then 16384 else if r = 12 then 32768 else if r = 13 then 65536 else 0 }

/-- The initial machine state is as `exampleHypotheses` needs it. -/
theorem riscvExampleMachine : ExampleMachine riscvTarget riscvSetMemPc 11 12 13
    riscvExampleBytes riscvExampleMs where
  set_ok := by
    intro m p s h hp
    have h' := (riscvOk_iff s).1 h
    exact (riscvOk_iff _).2 ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, hp⟩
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

/-- The hypotheses of `panToTargetCompileSemanticsRiscV` hold together. -/
theorem riscvHypothesesSatisfiable : ∃ c', isRiscvMachineConfig riscvExampleMc ∧
    CorrectnessHypotheses (Compiler.pancakeBackendConf riscvBackendConfig) riscvExampleMc exProg
      riscvExampleBytes [4] c' (some 2) (exS riscvExampleBytes) riscvExampleMs 0 2048 18424 63496
      exFfi 0 0 (ofString "main") := by
  obtain ⟨c', h⟩ := exampleHypotheses rfl riscvCompiledOk riscvExampleMachine
    (by decide +kernel) (by decide +kernel)
  exact ⟨c', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩

/-- `panToTargetCompileSemanticsRiscV` for `CorrectnessHypotheses` and a stack that is large
enough. -/
theorem riscvCompileSemantics_of_hypotheses {σ : Type}
    {mc : MachineConfig 64 RiscV.L3.riscv_state RiscVProjection}
    {pan_code : List (DeclHOL 64)} {bytes : List (BitVec 8)} {bitmaps : List (BitVec 64)}
    {c' : Backend.Config} {stack_max : Option Nat} {s : PanSemStateFiniteExact 64 σ}
    {ms : RiscV.L3.riscv_state} {globals_size heap_len : Nat} {adj_ptr2 adj_ptr4 : BitVec 64}
    {ffi : HolFfiState σ} {cbspace data_sp : Nat} {start : MlS}
    (hmc : isRiscvMachineConfig mc)
    (h : CorrectnessHypotheses (Compiler.pancakeBackendConf riscvBackendConfig) mc pan_code
      bytes bitmaps c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4
      ffi cbspace data_sp start)
    (hfit : optionLt stack_max (some (readLimits mc.target.config
      (Compiler.pancakeBackendConf riscvBackendConfig) mc ms).1) = true)
    (b : HolBehaviour) (hb : machineSemHOL mc ffi ms b) :
    b = PanSemStateFiniteExact.semanticsDecls s start pan_code := by
  have r := panToTargetCompileSemanticsRiscV mc pan_code bytes bitmaps c' stack_max s ms
    globals_size heap_len adj_ptr2 adj_ptr4 ffi cbspace data_sp start hmc h b hb
  rw [hfit] at r
  exact r

/-- The static stack bound, 2, is below the available stack, so the resource-limit escape of the
correctness theorem does not apply. -/
theorem riscvExampleStackFits : optionLt (some 2) (some (readLimits riscvExampleMc.target.config
    (Compiler.pancakeBackendConf riscvBackendConfig) riscvExampleMc
      riscvExampleMs).1) = true :=
  exStackFits _ riscvExampleMachine (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The only behaviour of the machine is the source program's. -/
theorem riscvExampleBehaviour (b : HolBehaviour)
    (h : machineSemHOL riscvExampleMc exFfi riscvExampleMs b) :
    b = .terminate .success exEvents := by
  obtain ⟨c', hmc, hyps⟩ := riscvHypothesesSatisfiable
  rw [← exSourceSemantics riscvExampleBytes]
  exact riscvCompileSemantics_of_hypotheses hmc hyps riscvExampleStackFits b h

/-- The compiled program, run on the L3 RISC-V model, halts successfully after one
FFI call, `put` with the byte 72. -/
theorem riscvExampleRuns : ∃ k ms' ffi',
    evaluateTargetHOL riscvExampleMc exFfi k riscvExampleMs = (.halt .success, ms', ffi') ∧
      ffi'.ioEvents = exEvents :=
  exRuns riscvExampleBehaviour

end Flapjack.Pancake.Proofs.PanToTarget
