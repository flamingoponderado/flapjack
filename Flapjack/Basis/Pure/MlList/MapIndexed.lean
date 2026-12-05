module

public import Flapjack.HolRef

@[expose] public section

/-!
# Cake `mllist$mapi`

Lean counterpart of `mapi_def` in
`cakeml/basis/pure/mllistScript.sml:364-368`: apply the function to the
element together with its index, counting from `n`.
-/

namespace Flapjack.Basis.Pure.MlList

/-- Original `mapi_def`: map with an index argument.  HOL's `let y = f n h in
y :: ...` is the direct application `f n h :: ...`. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "mapi_def"]
def mapi {α β : Type} (f : Nat → β → α) : Nat → List β → List α
  | _, [] => []
  | n, h :: t => f n h :: mapi f (n + 1) t

/-- HOL core `MAPi` (in `indexedListsTheory`): the index counts from zero and
    the recursive step composes the function with `SUC`, as in `MAPi_def`. -/
@[hol "HOL/src/list/src/indexedListsScript.sml" "MAPi_def"]
def holMapi {β α : Type} (f : Nat → β → α) : List β → List α
  | [] => []
  | h :: t => f 0 h :: holMapi (fun n x => f (n + 1) x) t

/-- The shifted function form of `mapi`, used to prove `MAPI_thm`. -/
private theorem holMapi_shift {β α : Type} (f : Nat → β → α) :
    ∀ (l : List β) (n : Nat), holMapi (fun i x => f (i + n) x) l = mapi f n l
  | [], _ => rfl
  | h :: t, n => by
      have ih := holMapi_shift f t (n + 1)
      have hfun : (fun i x => f (i + 1 + n) x) = (fun i x => f (i + (n + 1)) x) := by
        funext i x
        rw [show i + 1 + n = i + (n + 1) by omega]
      simp only [holMapi, mapi, Nat.zero_add]
      rw [← ih]
      congr 1
      exact congrArg (fun g => holMapi g t) hfun

/-- Original `MAPI_thm`: HOL's `MAPi` is `mapi` started at index zero. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "MAPI_thm"]
theorem holMapi_eq_mapi {β α : Type} (f : Nat → β → α) (l : List β) :
    holMapi f l = mapi f 0 l := by
  simpa using holMapi_shift f l 0

/-- Original `MAPI_thm_gen` (a `[local]` theorem): composing `MAPi`'s function
with a shift is `mapi` started at that offset. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "MAPI_thm_gen"]
theorem holMapi_gen {α β : Type} (f : Nat → α → β) (l : List α) (x : Nat) :
    holMapi (fun a => f (a + x)) l = mapi f x l :=
  holMapi_shift f l x

/-- Original `MAPi_ID`: indexing with the identity function is the identity.
HOL marks this `[simp]`; Lean keeps it as a function equality, so the attribute
is not reproduced (its pointwise form is a separate rewrite). -/
@[hol "cakeml/misc/miscScript.sml" "MAPi_ID"]
theorem holMapi_id {α : Type} :
    holMapi (fun (_ : Nat) (y : α) => y) = fun (l : List α) => l := by
  funext l
  induction l with
  | nil => rfl
  | cons h t ih => simp [holMapi, ih]

/-- Original `FST_UNZIP_MAPi`: the first components of an unzipped indexed map. -/
@[hol "cakeml/misc/miscScript.sml" "FST_UNZIP_MAPi"]
theorem fst_unzip_holMapi {β α γ : Type} (l : List β) (f : Nat → β → α × γ) :
    (holMapi f l).unzip.1 = holMapi (fun n x => (f n x).1) l := by
  induction l generalizing f with
  | nil => rfl
  | cons h t ih =>
    simp only [holMapi, List.unzip]
    rw [ih (fun n x => f (n + 1) x)]

/-- Original `SND_UNZIP_MAPi`: the second components of an unzipped indexed map. -/
@[hol "cakeml/misc/miscScript.sml" "SND_UNZIP_MAPi"]
theorem snd_unzip_holMapi {β α γ : Type} (l : List β) (f : Nat → β → α × γ) :
    (holMapi f l).unzip.2 = holMapi (fun n x => (f n x).2) l := by
  induction l generalizing f with
  | nil => rfl
  | cons h t ih =>
    simp only [holMapi, List.unzip]
    rw [ih (fun n x => f (n + 1) x)]

/-- Original `MAPi_eq_MAP`: a `MAPi` that ignores its index is a plain `MAP`. -/
@[hol "cakeml/compiler/backend/flat_patternScript.sml" "MAPi_eq_MAP"]
theorem holMapi_eq_map {β α : Type} (f : β → α) (xs : List β) :
    holMapi (fun _ x => f x) xs = List.map f xs := by
  induction xs with
  | nil => simp [holMapi]
  | cons x rest ih => simp [holMapi, ih]

/-- HOL core `FOLDRi` (`indexedListsScript.sml:112`): the indexed right fold,
whose recursion composes the function with `SUC`. -/
@[hol "HOL/src/list/src/indexedListsScript.sml" "FOLDRi_def"]
def holFoldri {α β : Type} (f : Nat → β → α → α) : List β → α → α
  | [], a => a
  | h :: t, a => f 0 h (holFoldri (fun n x y => f (n + 1) x y) t a)

/-- Original `FOLDR_MAPi`: folding a mapped list is the indexed fold. -/
@[hol "HOL/src/list/src/indexedListsScript.sml" "FOLDR_MAPi"]
theorem holFoldr_holMapi {α β γ : Type} (f : α → β → β) (g : Nat → γ → α)
    (a : β) (l : List γ) :
    List.foldr f a (holMapi g l) = holFoldri (fun n x => f (g n x)) l a := by
  induction l generalizing g a with
  | nil => rfl
  | cons h t ih =>
    simp only [holMapi, holFoldri, List.foldr_cons]
    rw [ih]

/-- Original `FOLDRi_APPEND`: the indexed fold of an appended list. -/
@[hol "HOL/src/list/src/indexedListsScript.sml" "FOLDRi_APPEND"]
theorem holFoldri_append {α β : Type} (f : Nat → α → β → β) (a : β)
    (l1 l2 : List α) :
    holFoldri f (l1 ++ l2) a
      = holFoldri f l1 (holFoldri (fun n x y => f (n + l1.length) x y) l2 a) := by
  induction l1 generalizing a f with
  | nil => simp [holFoldri]
  | cons h t ih =>
    simp only [List.cons_append, holFoldri, List.length_cons]
    rw [ih (fun n x y => f (n + 1) x y)]
    congr 1

end Flapjack.Basis.Pure.MlList
