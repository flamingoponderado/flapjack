module

public import Flapjack.Compiler.Backend.LabAddr.Proofs.Simulation

@[expose] public section

/-!
# The code after the pass has the semantics of the code, if that does not fail
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabFuse Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack

/-- The pass does nothing, or the relation holds for claims that are right. -/
theorem fold_cases {width : Nat} [NeZero width] (config : AsmConfigExact width)
    (code : LabProgHOL width) :
    fold config code = code ∨ ∃ claims : Lab → Dead, (∀ s, claims (.lab s 0) = 0) ∧
      (∀ sec ∈ code, Checked claims sec.lines) ∧ CodeTo config claims code (fold config code) := by
  unfold fold
  split
  · simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      refine .inr ⟨(allClaims code).find, find_zero _, checkClaims_checked hc.1, ?_⟩
      generalize (allClaims code).find = claims
      clear hc
      induction code with
      | nil => exact .nil
      | cons sec rest ih => exact .cons sec.sectionId (addrLines_to sec.lines) ih
    · exact .inl rfl
  · exact .inl rfl

/-- What the state has as compiler and as source of code to install does not matter, as the code
installs nothing. -/
theorem fold_semantics {width : Nat} [NeZero width] {C F : Type} (config : AsmConfigExact width)
    (t : LabSem.State width C F)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (h : noInstall t.code) (hpc : t.pc = 0)
    (hfail : semantics t ≠ .fail) :
    semantics { t with code := fold config t.code, compile := compile, compileOracle := oracle } =
      semantics t := by
  rcases fold_cases config t.code with hc | ⟨claims, hzero, hchecked, hto⟩
  · rw [hc]
    exact semantics_installNothing t compile oracle h
  · have hrun : ∀ clock, (evaluate { t with clock := clock }).1 ≠ .error := by
      intro clock he
      refine hfail ?_
      unfold semantics
      exact ite_eq_left ⟨clock, he⟩
    refine semantics_eq_of_clock _ t fun clock => ?_
    obtain ⟨dead, hat⟩ := at_start hto
    obtain ⟨extra, he⟩ := fold_simulation h hto (found hzero hto hchecked) compile oracle clock
      { t with clock := clock } t.regs [] dead rfl rfl (by rw [hpc]; exact hat)
      (SameBut.refl _ _).agree
    rcases he with he | he
    · exact absurd he (hrun _)
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      exact ⟨extra, h1, h2⟩

end Flapjack.Compiler.Backend.LabAddr
