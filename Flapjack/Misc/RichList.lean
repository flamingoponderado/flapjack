module

public import Flapjack.HolRef
public import Batteries.Data.List.Basic
public import Flapjack.Misc.List

@[expose] public section

/-! List-relation results from HOL rich_list. -/
namespace Flapjack

/-- Replicated lists are pointwise related exactly when a nonzero length
requires the repeated values to be related. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "LIST_REL_REPLICATE_same"]
theorem forall₂_replicate_iff {α β : Type} (relation : α → β → Prop)
    (n : Nat) (x : α) (y : β) :
    List.Forall₂ relation (List.replicate n x) (List.replicate n y) ↔
      (0 < n → relation x y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro related _
      cases related with
      | cons head _ => exact head
    · intro related
      have head := related (Nat.zero_lt_succ n)
      exact .cons head (ih.mpr (fun _ => head))

end Flapjack

namespace Flapjack

/-- Original `SPLITP[nocompute]`: split a list at the first element satisfying
`P`. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "SPLITP"]
def splitP {α : Type} (P : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | h :: t =>
    if P h then ([], h :: t)
    else (h :: (splitP P t).1, (splitP P t).2)

/-- Original `SPLITL_def`: split a list at the first element failing `P`. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "SPLITL_def"]
def splitL {α : Type} (P : α → Bool) : List α → List α × List α :=
  splitP (fun x => !(P x))

/-- Original `SPLITP_NIL_FST_IMP`: an empty first component means nothing was
consumed. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "SPLITP_NIL_FST_IMP"]
theorem splitP_nil_fst {α : Type} (P : α → Bool) (ls r : List α) :
    splitP P ls = ([], r) → r = ls := by
  induction ls generalizing r with
  | nil =>
    intro hsplit
    rw [splitP, Prod.mk.injEq] at hsplit
    exact hsplit.2.symm
  | cons h t ih =>
    intro hsplit
    by_cases hp : P h
    · rw [splitP, ite_eq_left hp, Prod.mk.injEq] at hsplit
      exact hsplit.2.symm
    · rw [splitP, ite_eq_right hp, Prod.mk.injEq] at hsplit
      exact absurd hsplit.1 (by simp)

/-- Original `SPLITP_JOIN`: the two components join back to the input. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "SPLITP_JOIN"]
theorem splitP_join {α : Type} (P : α → Bool) (ls l r : List α) :
    splitP P ls = (l, r) → ls = l ++ r := by
  induction ls generalizing l r with
  | nil =>
    intro hsplit
    rw [splitP, Prod.mk.injEq] at hsplit
    rw [← hsplit.1, ← hsplit.2]
    rfl
  | cons h t ih =>
    intro hsplit
    by_cases hp : P h
    · rw [splitP, ite_eq_left hp, Prod.mk.injEq] at hsplit
      rw [← hsplit.1, ← hsplit.2]
      rfl
    · rw [splitP, ite_eq_right hp, Prod.mk.injEq] at hsplit
      have ht : t = (splitP P t).1 ++ (splitP P t).2 := ih _ _ rfl
      rw [← hsplit.1, ← hsplit.2]
      have hcons : h :: t = h :: ((splitP P t).1 ++ (splitP P t).2) :=
        congrArg (List.cons h) ht
      rw [hcons]
      rfl

/-- Original `SPLITP_APPEND`: appending after the split point keeps the first
component and appends to the remainder. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "SPLITP_APPEND"]
theorem splitP_append {α : Type} (P : α → Bool) (l1 l2 : List α) :
    splitP P (l1 ++ l2) =
      if l1.any P then ((splitP P l1).1, (splitP P l1).2 ++ l2)
      else (l1 ++ (splitP P l2).1, (splitP P l2).2) := by
  induction l1 with
  | nil =>
    generalize h : splitP P l2 = p
    obtain ⟨a, b⟩ := p
    simp [h]
  | cons h t ih =>
    by_cases hp : P h
    · simp [splitP, hp]
    · have hpf : P h = false := by simpa using hp
      rw [List.cons_append, splitP, ite_eq_right hp, splitP, ite_eq_right hp,
        List.any_cons, hpf, Bool.false_or]
      by_cases ht : t.any P
      · rw [ih]
        simp only [ite_eq_left ht]
      · rw [ih]
        simp only [ite_eq_right ht]
        rfl

/-- Original `SPLITP_NIL_SND_EVERY`: nothing is left over exactly when the split
consumed the whole list of non-`P` elements. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "SPLITP_NIL_SND_EVERY"]
theorem splitP_snd_nil_iff {α : Type} (P : α → Bool) (ls r : List α) :
    splitP P ls = (r, []) ↔ r = ls ∧ ls.all (fun x => !(P x)) = true := by
  induction ls generalizing r with
  | nil => simp [splitP]
  | cons h t ih =>
    by_cases hp : P h
    · rw [splitP, ite_eq_left hp, Prod.mk.injEq]
      constructor
      · intro h
        exact absurd h.2 (by simp)
      · rintro ⟨hr, hall⟩
        rw [List.all_cons, hp, Bool.not_true, Bool.false_and] at hall
        exact absurd hall (by simp)
    · have hpf : P h = false := by simpa using hp
      rw [splitP, ite_eq_right hp, List.all_cons, hpf, Bool.not_false, Bool.true_and]
      constructor
      · intro hsplit
        rw [Prod.mk.injEq] at hsplit
        obtain ⟨hl, hr⟩ := hsplit
        have hpair : splitP P t = ((splitP P t).1, []) := by
          rw [Prod.mk.injEq]
          exact ⟨rfl, hr⟩
        have hall : t.all (fun x => !(P x)) = true := (ih (splitP P t).1).mp hpair |>.2
        have hsplit_t : splitP P t = (t, []) := (ih t).mpr ⟨rfl, hall⟩
        have hft : (splitP P t).1 = t := by rw [hsplit_t]
        exact ⟨by rw [← hl, hft], hall⟩
      · rintro ⟨hr, hall⟩
        have hsplit_t : splitP P t = (t, []) := (ih t).mpr ⟨rfl, hall⟩
        rw [Prod.mk.injEq]
        exact ⟨by rw [hr, hsplit_t], by rw [hsplit_t]⟩

/-- Original `SPLITP_MONO` (re-proved as a `[local]` theorem inside
    `HOL/src/string/stringScript.sml`): the remainder of a split is no longer
    than the list. -/
@[hol "HOL/src/string/stringScript.sml" "SPLITP_MONO"]
theorem splitP_snd_length_le {α : Type} (P : α → Bool) (l : List α) :
    (splitP P l).2.length ≤ l.length := by
  induction l with
  | nil => simp [splitP]
  | cons h t ih =>
    by_cases hp : P h
    · simp [splitP, hp]
    · simp [splitP, hp]
      omega

/-- Original `SPLITP_CONS_IMP`: a split whose second component is nonempty has
an element satisfying the predicate. -/
@[hol "cakeml/misc/miscScript.sml" "SPLITP_CONS_IMP"]
theorem splitPConsImp {α : Type} :
    ∀ (ls : List α) (l' r : List α) (P : α → Bool),
      splitP P ls = (l', r) ∧ r ≠ [] → ls.any P := by
  intro ls
  induction ls with
  | nil =>
    intro l' r P h
    obtain ⟨hsplit, hr⟩ := h
    simp [splitP] at hsplit
    exact absurd hsplit.2 hr
  | cons hd tl ih =>
    intro l' r P h
    obtain ⟨hsplit, hr⟩ := h
    cases hp : P hd with
    | true =>
      rw [splitP, hp] at hsplit
      simp only at hsplit
      rw [List.any_cons, hp]
      rfl
    | false =>
      rw [splitP, hp] at hsplit
      obtain ⟨-, rfl⟩ := hsplit
      rw [List.any_cons, hp]
      exact ih _ _ P ⟨rfl, hr⟩

/-- Original `SND_SPLITP_DROP`: dropping a prefix on which the predicate fails
does not change the second component of the split. -/
@[hol "cakeml/misc/miscScript.sml" "SND_SPLITP_DROP"]
theorem splitPSndDrop {α : Type} (P : α → Bool) (n : Nat) (l : List α)
    (h : (l.take n).all (fun x => ! P x) = true) :
    (splitP P (l.drop n)).2 = (splitP P l).2 := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [splitP]
    | cons hd tl =>
      rw [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hhd, htl⟩ := h
      have hfalse : P hd = false := by
        cases hp : P hd with
        | true => rw [hp] at hhd
                  simp at hhd
        | false => rfl
      rw [List.drop_succ_cons, splitP, hfalse]
      exact ih tl htl

/-- HOL `LIST_ELEM_COUNT` (`rich_listScript.sml:158`): the number of entries
    equal to `e`.  HOL's total equality is rendered through `DecidableEq`. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "LIST_ELEM_COUNT_DEF"]
def listElemCount {α : Type} [DecidableEq α] (e : α) (l : List α) : Nat :=
  (l.filter (fun x => decide (x = e))).length

/-- Original `LIST_ELEM_COUNT_CONS`: the count splits over a cons.  HOL
    declares it `[local]`. -/
@[hol "cakeml/misc/miscScript.sml" "LIST_ELEM_COUNT_CONS"]
theorem listElemCount_cons {α : Type} [DecidableEq α] (h : α) (t : List α) (a : α) :
    listElemCount a (h :: t) = listElemCount a [h] + listElemCount a t := by
  simp only [listElemCount, List.filter_cons]
  by_cases hh : h = a
  · simp [hh]
    omega
  · simp [hh]

/-- Original `EVERY_NOT_IMP`: a list with no entry equal to `a` counts zero.
    HOL declares it `[local]`. -/
@[hol "cakeml/misc/miscScript.sml" "EVERY_NOT_IMP"]
theorem every_not_imp {α : Type} [DecidableEq α] (ls : List α) (a : α)
    (h : ∀ x ∈ ls, x ≠ a) : listElemCount a ls = 0 := by
  induction ls with
  | nil => simp [listElemCount]
  | cons x t ih =>
    have hx : x ≠ a := h x (by simp)
    have ht : ∀ y ∈ t, y ≠ a := fun y hy => h y (by simp [hy])
    rw [listElemCount_cons, ih ht, Nat.add_zero]
    simp only [listElemCount, List.filter_cons]
    simp [hx]

/-- HOL `COUNT_LIST` (`rich_listScript.sml:162`): `[0; 1; ...; n - 1]`. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "COUNT_LIST_def"]
def countList : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: (countList n).map (· + 1)

/-- Original `FRONT_COUNT_IMP` (`miscScript.sml:2459`, `[local]`): dropping
the last element changes an element count by at most one. HOL's `FRONT` is the
tagged `holFront` and `LIST_ELEM_COUNT` the tagged `listElemCount`. -/
@[hol "cakeml/misc/miscScript.sml" "FRONT_COUNT_IMP" 2459]
theorem front_count_imp {α : Type} [DecidableEq α] (l1 l2 : List α) (a : α) :
    l1 ≠ [] ∧ holFront l1 = l2 →
      listElemCount a l2 = listElemCount a l1 ∨
        listElemCount a l2 + 1 = listElemCount a l1 := by
  induction l1 generalizing l2 with
  | nil =>
    rintro ⟨hne, -⟩
    exact absurd rfl hne
  | cons x xs ih =>
    rintro ⟨-, hfront⟩
    cases xs with
    | nil =>
      simp only [holFront] at hfront
      subst hfront
      by_cases h : x = a
      · simp [listElemCount, h]
      · simp [listElemCount, h]
    | cons y ys =>
      simp only [holFront] at hfront
      subst hfront
      have ih' := ih (holFront (y :: ys)) ⟨by simp, rfl⟩
      rw [listElemCount_cons x (holFront (y :: ys)) a,
        listElemCount_cons x (y :: ys) a]
      omega

end Flapjack
