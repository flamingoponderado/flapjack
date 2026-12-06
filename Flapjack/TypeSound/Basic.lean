module

public import Flapjack.SemanticPrimitivesHOL.Control
public import Flapjack.TypeSystemHOL.Environments
public import Flapjack.AstHOL
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Lattice

@[expose] public section

/-! Basic lemmas of `cakeml/semantics/proofs/typeSoundScript.sml`. -/
namespace Flapjack.TypeSound

open Flapjack Flapjack.SemanticPrimitivesHOL Flapjack.TypeSystemHOL Flapjack.AstHOL
  Flapjack.Basis.Pure.MlString

/-- Flapjack infrastructure: `LIST_REL` (Lean `List.Forall₂`) is closed under
    list append. HOL's `EVERY2_APPEND_suff` is not ported separately. -/
private theorem forall₂_append {α β : Type} {R : α → β → Prop} {l1 m1 : List α}
    {l2 m2 : List β} (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) :
    List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hc _ ih => exact List.Forall₂.cons hc ih

/-- Original `list_rel_flat` (`typeSoundScript.sml:34`): a relation holds
    pointwise between two lists of lists exactly when it holds between their
    flattened lists. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "list_rel_flat"]
theorem listRelFlat {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List (List α)) (l2 : List (List β)),
      List.Forall₂ (List.Forall₂ R) l1 l2 →
      List.Forall₂ R l1.flatten l2.flatten := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases h
    simp
  | cons x xs ih =>
    intro l2 h
    cases h with
    | cons hx hxs =>
      simp only [List.flatten_cons]
      exact forall₂_append hx (ih _ hxs)

/-- Original `disjoint_image` (`typeSoundScript.sml:52`): images under the same
    function being disjoint implies the sources are disjoint. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "disjoint_image"]
theorem disjointImage {α β : Type} (s1 s2 : Set α) (f : α → β) :
    Disjoint (f '' s1) (f '' s2) → Disjoint s1 s2 := by
  intro h
  rw [Set.disjoint_left] at h ⊢
  intro x hx1 hx2
  exact h ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩

/-- Original `v_unchanged` (`typeSoundScript.sml:75`): updating the value
    environment to itself leaves the declarative environment unchanged. HOL's
    unused `!x` binder is kept as `_x`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "v_unchanged"]
theorem v_unchanged {α : Type} (tenv : TypeEnv) (_x : α) :
    { tenv with v := tenv.v } = tenv := rfl

/-- Original `check_dup_ctors_thm` (`typeSoundScript.sml:81`): a type definition
    passes the duplicate-constructor check exactly when its constructor names
    are distinct. HOL's `ALL_DISTINCT` is Bool-valued, so Lean writes
    `decide (…).Nodup`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "check_dup_ctors_thm"]
theorem checkDupCtors_thm (tvs : List MlString) (tn : MlString)
    (condefs : List (MlString × List AstT)) :
    checkDupCtors (tvs, tn, condefs) = decide (condefs.map Prod.fst).Nodup := rfl

end Flapjack.TypeSound
