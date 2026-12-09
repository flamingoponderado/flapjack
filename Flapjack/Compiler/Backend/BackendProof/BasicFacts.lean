module

public import Flapjack.Misc.Permutes
public import Flapjack.Compiler.Backend.Backend.Progs
public import Flapjack.Compiler.Backend.FlatToClos.Compile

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

/-- Original `keep_progs_T` (`backendProofScript.sml:487`, `[local]`): keeping
programs under a true flag is the identity. HOL's `I` is Lean's `id` and its
`T` is `true`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "keep_progs_T" 487]
theorem keepProgs_true {α : Type} :
    (Backend.keepProgs (α := α) true : List α → List α) = id := by
  funext ps
  simp [Backend.keepProgs]

/-- Original `SND_flat_to_clos_inc_compile` (`backendProofScript.sml:1066`,
`[local]`): HOL derives it by rewriting `SND (flat_to_clos_inc_compile p)`
with `inc_compile_decs_def`, so its right side is the one-step unfolding with
the `let` still in place; the Lean statement keeps that same equation, which
holds definitionally. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "SND_flat_to_clos_inc_compile" 1066]
theorem snd_incCompileDecs {α : Type} (p : List FlatLang.Exp) :
    (FlatToClos.incCompileDecs (α := α) p).2 =
      (let xs := FlatToClos.compileDecs p ++
          FlatToClos.compileDecs [.con .none none []]
       (ClosInterp.insertInterp xs, [])).2 := rfl

end Flapjack.Compiler.Backend.BackendProof
