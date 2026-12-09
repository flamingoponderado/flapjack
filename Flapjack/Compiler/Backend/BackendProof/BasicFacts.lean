module

public import Flapjack.Misc.Permutes

@[expose] public section

/-! backendProofScript.sml: the `[local]` helper lemmas shared by the later
`compile_correct` development. -/
namespace Flapjack.Compiler.Backend.BackendProof
open Flapjack

/-- Original `FST_SND_EQ` (`backendProofScript.sml:2880`, `[local]`): a pair
equals `(y, z)` exactly when its components do, in either hypothesis order.
HOL's `FST`/`SND` are Lean's `Prod.fst`/`Prod.snd` projections. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "FST_SND_EQ" 2880]
theorem fstSndEq {α β : Type} (x : α × β) (y : α) (z : β) :
    (x.1 = y ∧ x.2 = z ↔ x = (y, z)) ∧ (x.2 = z ∧ x.1 = y ↔ x = (y, z)) := by
  refine ⟨?_, ?_⟩
  · rw [Prod.ext_iff]
  · rw [Prod.ext_iff]
    simp [and_comm]

/-- Original `PERMUTE_IMP_LINV` (`backendProofScript.sml:2887`, `[local]`): for
a permutation of `UNIV`, `LINV` is the two-sided inverse. HOL's `BIJ_LINV_INV`
is the tagged `holLinvDef` and `LINV_DEF` is `apply_holLinv_of_surjective` on
the surjective half; HOL types are inhabited, so the Lean statement carries the
reviewed `[Nonempty α]` instance for `holLinv`'s `holThe`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "PERMUTE_IMP_LINV" 2887
  (total_function_inhabitants := [α])]
theorem permuteImpLinv {α : Type} [Nonempty α] (f : α → α) :
    holPermutes f (fun _ => True) → ∀ x y, (y = holLinv f (fun _ => True) x ↔ x = f y) := by
  intro hperm x y
  have hsurj : Function.Surjective f := fun z => by
    obtain ⟨a, _, ha⟩ := hperm.2.2 z trivial
    exact ⟨a, ha⟩
  constructor
  · intro hy
    have hx := apply_holLinv_of_surjective hsurj x
    rw [← hy] at hx
    exact hx.symm
  · intro hxy
    rw [hxy]
    exact (holLinvDef f (fun _ => True) (fun _ => True) hperm.1 y trivial).symm

end Flapjack.Compiler.Backend.BackendProof
