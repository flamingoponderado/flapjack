module

public import Flapjack.HolRef
public import Flapjack.Basis.Pure.MlList.MapIndexed

@[expose] public section

/-!
# Cake `mllist` folds

Lean counterparts of `foldl_def`, `foldli_aux_def`, `foldli_def` and
`foldl_intro` in `cakeml/basis/pure/mllistScript.sml:443-483`.

`foldli_thm` states the result through HOL `FOLDRi`, which is ported as
`holFoldri` in `MlList/MapIndexed.lean`, so both source theorems are included
here.
-/

namespace Flapjack.Basis.Pure.MlList

/-- Original `foldl_def`: fold from the left, element before accumulator. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "foldl_def"]
def foldl {α β : Type} (f : β → α → α) : α → List β → α
  | e, [] => e
  | e, h :: t => foldl f (f h e) t

/-- Original `foldli_aux_def`: left fold with an index counter. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "foldli_aux_def"]
def foldliAux {α β : Type} (f : Nat → β → α → α) : α → Nat → List β → α
  | e, _, [] => e
  | e, n, h :: t => foldliAux f (f n h e) (n + 1) t

/-- Original `foldli_def`: the indexed fold started at zero. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "foldli_def"]
def foldli {α β : Type} (f : Nat → β → α → α) (e : α) (l : List β) : α :=
  foldliAux f e 0 l

/-- Original `foldl_intro`: HOL `FOLDL` is `foldl` with flipped arguments. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "foldl_intro"]
theorem foldlIntro {α β : Type} (xs : List α) (x : β) (f : β → α → β) :
    List.foldl f x xs = foldl (fun x acc => f acc x) x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons h t ih =>
      simp only [List.foldl, foldl]
      exact ih (f x h)

/-- Original `foldli_aux_thm` (a `[local]` theorem): the indexed fold is HOL's
`FOLDRi` over the reversed list, with the index counted from the end. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "foldli_aux_thm"]
theorem foldliAux_thm {α β : Type} (l : List α) (f : Nat → α → β → β) (e : β) (n : Nat) :
    foldliAux f e n l
      = holFoldri (fun n' x y => f (l.length + n - (n' + 1)) x y) l.reverse e := by
  induction l generalizing e n with
  | nil => simp [foldliAux, holFoldri]
  | cons h t ih =>
    rw [foldliAux, List.reverse_cons, holFoldri_append]
    have hinner :
        holFoldri (fun m x y => f ((h :: t).length + n - (m + t.reverse.length + 1)) x y)
          [h] e = f n h e := by
      simp only [holFoldri, Nat.zero_add, List.length_cons, List.length_reverse]
      congr 2
      omega
    rw [hinner]
    rw [ih (f n h e) (n + 1)]
    congr 1
    funext n' x y
    simp only [List.length_cons]
    congr 1
    omega

/-- Original `foldli_thm`: the indexed fold started at zero. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "foldli_thm"]
theorem foldli_thm {α β : Type} (f : Nat → α → β → β) (e : β) (l : List α) :
    foldli f e l = holFoldri (fun n' x y => f (l.length - (n' + 1)) x y) l.reverse e := by
  rw [foldli, foldliAux_thm]
  simp

end Flapjack.Basis.Pure.MlList
