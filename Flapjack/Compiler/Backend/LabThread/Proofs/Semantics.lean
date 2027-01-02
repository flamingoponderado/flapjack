module

public import Flapjack.Compiler.Backend.LabThread.Proofs.Simulation
public import Flapjack.Compiler.Backend.LabProps.SemanticsOfClock

@[expose] public section

/-!
# The threaded code has the semantics of the code
-/

namespace Flapjack.Compiler.Backend.LabThread

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

section

variable {width : Nat} [NeZero width]

/-- What can be fetched are the lines that are not labels. -/
theorem fetch_iff (code : LabProgHOL width) (line : LabLineHOL width) :
    (∃ pc, asmFetchAux pc code = some line) ↔
      isLabelHOL line = false ∧ ∃ sec ∈ code, line ∈ sec.lines := by
  induction code with
  | nil => simp [asmFetchAux]
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    induction lines with
    | nil => simpa [asmFetchAux] using ih
    | cons head lines ihl =>
      have : (∃ pc, asmFetchAux pc (⟨k, head :: lines⟩ :: rest) = some line) ↔
          (isLabelHOL head = false ∧ head = line) ∨
            ∃ pc, asmFetchAux pc (⟨k, lines⟩ :: rest) = some line := by
        by_cases h : isLabelHOL head = true
        · simp [asmFetchAux, h]
        · constructor
          · rintro ⟨pc, hpc⟩
            cases pc with
            | zero => exact .inl ⟨by simpa using h, by simpa [asmFetchAux, h] using hpc⟩
            | succ pc => exact .inr ⟨pc, by simpa [asmFetchAux, h] using hpc⟩
          · rintro (⟨_, rfl⟩ | ⟨pc, hpc⟩)
            · exact ⟨0, by simp [asmFetchAux, h]⟩
            · exact ⟨pc + 1, by simpa [asmFetchAux, h] using hpc⟩
      rw [this, ihl]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (⟨hl, rfl⟩ | ⟨hl, h⟩)
        · exact ⟨hl, .inl (.inl rfl)⟩
        · exact ⟨hl, h.imp .inr id⟩
      · rintro ⟨hl, (rfl | h) | h⟩
        · exact .inl ⟨hl, rfl⟩
        · exact .inr ⟨hl, .inl h⟩
        · exact .inr ⟨hl, .inr h⟩

theorem thread_of_noInstall (code : LabProgHOL width) (h : noInstall code) :
    thread code = threadJumps code := by
  unfold thread
  apply ite_eq_right
  simp only [List.any_eq_true, not_exists, not_and]
  intro sec hsec line hline hinstall
  cases line with
  | labAsm instruction w bytes len =>
    cases instruction with
    | install =>
      obtain ⟨pc, hpc⟩ := (fetch_iff code _).mpr ⟨rfl, sec, hsec, hline⟩
      exact h pc w bytes len hpc
    | _ => simp [isInstall] at hinstall
  | _ => simp [isInstall] at hinstall

end

/-- The initial state does not have to be at position 0. What the state has as
compiler and as source of code to install does not matter, as the code installs nothing. -/
theorem thread_semantics {width : Nat} [NeZero width] {C F : Type}
    (t : LabSem.State width C F)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (h : noInstall t.code) :
    semantics { t with code := thread t.code, compile := compile, compileOracle := oracle } =
      semantics t := by
  rw [thread_of_noInstall t.code h]
  refine semantics_eq_of_clock _ t fun clock => ?_
  obtain ⟨extra, he⟩ := threadJumps_simulation clock { t with clock := clock } compile oracle rfl h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  exact ⟨extra, h1, h2⟩

end Flapjack.Compiler.Backend.LabThread
