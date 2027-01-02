module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Simulation

@[expose] public section

/-!
# The code after the pass has the semantics of the code
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack

/-- The pass does nothing, or the relation holds for claims that are right. -/
theorem fuse_cases {width : Nat} [NeZero width] (config : AsmConfigExact width)
    (code : LabProgHOL width) :
    fuse config code = code ∨ width = 64 ∧ ∃ claims : Lab → Dead, (∀ s, claims (.lab s 0) = 0) ∧
      (∀ sec ∈ code, Checked claims sec.lines) ∧ FusedCode config claims code (fuse config code) := by
  unfold fuse
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      refine .inr ⟨h.2, (allClaims code).find, find_zero _, checkClaims_checked hc.1, ?_⟩
      generalize (allClaims code).find = claims
      clear hc
      induction code with
      | nil => exact .nil
      | cons sec rest ih => exact .cons sec.sectionId (fuseLines_fused config claims sec.lines) ih
    · exact .inl rfl
  · exact .inl rfl

/-- What the state has as compiler and as source of code to install does not matter, as the code
installs nothing. -/
theorem fuse_semantics {width : Nat} [NeZero width] {C F : Type} (config : AsmConfigExact width)
    (t : LabSem.State width C F)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (h : noInstall t.code) (hpc : t.pc = 0) :
    semantics { t with code := fuse config t.code, compile := compile, compileOracle := oracle } =
      semantics t := by
  rcases fuse_cases config t.code with hc | ⟨hw, claims, hzero, hchecked, hfused⟩
  · rw [hc]
    exact semantics_installNothing t compile oracle h
  · refine semantics_eq_of_clock _ t fun clock => ?_
    obtain ⟨dead, hat⟩ := at_start hfused
    obtain ⟨extra, he⟩ := fused_simulation (by omega) h hfused (found hzero hfused hchecked) compile
      oracle clock { t with clock := clock } t.regs dead rfl rfl (by rw [hpc]; exact hat)
      (SameBut.refl _ _)
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact ⟨extra, h1, h2⟩

end Flapjack.Compiler.Backend.LabFuse
