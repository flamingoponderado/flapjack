module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Registers
public import Flapjack.Compiler.Backend.LabProps.OtherCode

@[expose] public section

/-!
# One step of two codes that have an instruction without a jump at the same position
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

/-- The line changes the state by `f`, which does not look at the code or the clock, and goes on. -/
structure Straight (f : LabSem.State width C F → LabSem.State width C F) (line : CodeLine width) :
    Prop where
  run : ∀ s : LabSem.State width C F, s.clock ≠ 0 → asmFetchAux s.pc s.code = some line →
    evaluate s = if (f s).failed then (.error, s) else evaluate (incPc (decClock (f s)))
  other : ∀ code compile oracle clock s,
    f (LabProps.other code compile oracle clock s) = LabProps.other code compile oracle clock (f s)
  pc : ∀ s, (f s).pc = s.pc

theorem straight_inst (instruction : HolInst width) (bytes : List (BitVec 8)) (len : Nat) :
    Straight (C := C) (F := F) (asmInst instruction) (.asm (.asmi (.inst instruction)) bytes len) where
  run := fun s hc h => evaluate_inst s instruction bytes len hc h
  other := fun code compile oracle clock s => asmInst_other instruction code compile oracle clock s
  pc := fun s => (asmInstConsts instruction s).1

theorem straight_ext (instruction : AsmExt) (bytes : List (BitVec 8)) (len : Nat) :
    Straight (width := width) (C := C) (F := F) (asmExt instruction)
      (.asm (.asmi (.ext instruction)) bytes len) where
  run := fun s hc h => evaluate_ext s instruction bytes len hc h
  other := fun code compile oracle clock s => asmExt_other instruction code compile oracle clock s
  pc := fun s => (asmExtConsts instruction s).1

theorem Straight.keeps {f : LabSem.State width C F → LabSem.State width C F} {line : CodeLine width}
    (hf : Straight f line) (s : LabSem.State width C F) :
    (f s).code = s.code ∧ (f s).clock = s.clock := by
  have h : f s = LabProps.other s.code s.compile s.compileOracle s.clock (f s) :=
    hf.other s.code s.compile s.compileOracle s.clock s
  have h1 := congrArg State.code h
  have h2 := congrArg State.clock h
  exact ⟨h1, h2⟩

/-- `R` holds for the outcomes if it does after the step. If the old code fails here, `failed` has to
say why it holds. -/
theorem Straight.step {R : MachineResult × HolFfiState F → MachineResult × HolFfiState F → Prop}
    {f g : LabSem.State width C F → LabSem.State width C F} {line line' : CodeLine width}
    (hf : Straight f line) (hg : Straight g line') (t : LabSem.State width C F)
    (r' : Nat → WordLocW width) (code' : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (hclock : t.clock ≠ 0)
    (h1 : asmFetchAux t.pc t.code = some line) (h2 : asmFetchAux t.pc code' = some line')
    (failed : (f t).failed = true → R (.error, t.ffi) (outcome (evaluate
      (LabProps.other code' compile oracle t.clock (withRegs r' t)))))
    (next : (f t).failed = false → ∃ r'', g (withRegs r' t) = withRegs r'' (f t) ∧
      ∃ extra, R (outcome (evaluate { f t with pc := t.pc + 1, clock := t.clock + extra - 1 }))
        (outcome (evaluate (LabProps.other code' compile oracle (t.clock - 1)
          (withRegs r'' { f t with pc := t.pc + 1 }))))) :
    ∃ extra, R (outcome (evaluate { t with clock := t.clock + extra }))
      (outcome (evaluate (LabProps.other code' compile oracle t.clock (withRegs r' t)))) := by
  have keeps : f t = LabProps.other t.code t.compile t.compileOracle t.clock (f t) :=
    hf.other t.code t.compile t.compileOracle t.clock t
  have hcode := congrArg State.code keeps
  have hcompile := congrArg State.compile keeps
  have horacle := congrArg State.compileOracle keeps
  simp only [LabProps.other] at hcode hcompile horacle
  have g1 : ∀ extra, evaluate { t with clock := t.clock + extra } =
      if (f t).failed then (.error, { t with clock := t.clock + extra })
      else evaluate { f t with pc := t.pc + 1, clock := t.clock + extra - 1 } := by
    intro extra
    have h := hf.run (LabProps.other t.code t.compile t.compileOracle (t.clock + extra) t)
      (by simp only [LabProps.other]; omega) h1
    rw [hf.other] at h
    refine h.trans ?_
    simp only [LabProps.other, incPc, decClock, hcode, hcompile, horacle, hf.pc]
  have g2 := hg.run (LabProps.other code' compile oracle t.clock (withRegs r' t)) hclock h2
  rw [hg.other] at g2
  cases hfail : (f t).failed with
  | true => exact ⟨0, by rw [g1, hfail]; exact failed hfail⟩
  | false =>
    obtain ⟨r'', he, extra, h⟩ := next hfail
    refine ⟨extra, ?_⟩
    have hfail' : (LabProps.other code' compile oracle t.clock (withRegs r'' (f t))).failed = false :=
      hfail
    rw [g1, g2, he, hfail, hfail']
    simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [LabProps.other, incPc, decClock, withRegs, hf.pc] using h

end Flapjack.Compiler.Backend.LabFuse
