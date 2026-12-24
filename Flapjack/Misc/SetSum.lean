module

public import Flapjack.HolRef
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# HOL `pred_set` `SUM_SET`

`SUM_SET = SUM_IMAGE I` (`pred_setScript.sml:6423`) sums the elements of a set
of naturals. HOL sets are predicates; on a finite set the sum is the Finset sum
over `s.Finite.toFinset`. HOL's `SUM_IMAGE` is only specified on finite sets,
so the rendering fixes the infinite case to `0`; every tagged theorem carries
the `FINITE` hypothesis that makes the value specified.
-/

namespace Flapjack

open Classical

/-- HOL `SUM_SET = SUM_IMAGE I` (`pred_setScript.sml:6423`). -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_DEF"]
noncomputable def holSumSet (s : Set Nat) : Nat := by
  classical
  exact if h : s.Finite then ∑ x ∈ h.toFinset, x else 0

/-- On a finite set the sum is the Finset sum over the chosen enumeration. -/
theorem holSumSet_finite {s : Set Nat} (h : s.Finite) :
    holSumSet s = ∑ x ∈ h.toFinset, x := by
  unfold holSumSet
  rw [dite_eq_left h]

/-- `insert` enumerates as the Finset insert. -/
theorem toFinset_insert_eq {s : Set Nat} {x : Nat} (hs : s.Finite) :
    (hs.insert x).toFinset = insert x hs.toFinset := by
  ext y
  simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, Finset.mem_insert]

/-- Removing one element enumerates as the Finset erase. -/
theorem toFinset_sdiff_eq {s : Set Nat} {x : Nat} (hs : s.Finite) :
    (Set.Finite.sdiff (t := {x}) hs).toFinset = hs.toFinset.erase x := by
  ext y
  simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff,
    Finset.mem_erase]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Original `SUM_SET_EMPTY`: the empty set sums to zero. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_EMPTY"]
theorem holSumSet_empty : holSumSet ∅ = 0 := by
  rw [holSumSet_finite Set.finite_empty, Set.Finite.toFinset_empty]
  simp

/-- Original `SUM_SET_THM`: the empty sum and the insert rule. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_THM"]
theorem holSumSet_thm :
    holSumSet ∅ = 0 ∧
      ∀ x s, s.Finite → holSumSet (insert x s) = x + holSumSet (s \ {x}) := by
  refine ⟨holSumSet_empty, fun x s hs => ?_⟩
  rw [holSumSet_finite (hs.insert x), holSumSet_finite (Set.Finite.sdiff (t := {x}) hs)]
  rw [toFinset_insert_eq hs, toFinset_sdiff_eq hs]
  by_cases hx : x ∈ hs.toFinset
  · rw [Finset.insert_eq_of_mem hx]
    have hsum := Finset.sum_erase_add hs.toFinset (fun y => y) hx
    omega
  · rw [Finset.sum_insert hx, Finset.erase_eq_of_notMem hx]

/-- Original `SUM_SET_SING`: a singleton sums to its element. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_SING"]
theorem holSumSet_sing (n : Nat) : holSumSet {n} = n := by
  rw [holSumSet_finite (Set.finite_singleton n), Set.Finite.toFinset_singleton]
  simp

/-- Original `SUM_SET_INSERT`: inserting a fresh element adds it. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_INSERT"]
theorem holSumSet_insert {s : Set Nat} {x : Nat} (h : s.Finite ∧ x ∉ s) :
    holSumSet (insert x s) = x + holSumSet s := by
  obtain ⟨hs, hx⟩ := h
  rw [holSumSet_finite (hs.insert x), holSumSet_finite hs, toFinset_insert_eq hs]
  have hx' : x ∉ hs.toFinset := by simpa [Set.Finite.mem_toFinset] using hx
  rw [Finset.sum_insert hx']

/-- Original `SUM_SET_SUBSET_LE`: a subset sums no more. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_SUBSET_LE"]
theorem holSumSet_subset_le {s t : Set Nat} (h : t.Finite ∧ s ⊆ t) :
    holSumSet s ≤ holSumSet t := by
  obtain ⟨ht, hsub⟩ := h
  have hs : s.Finite := ht.subset hsub
  rw [holSumSet_finite hs, holSumSet_finite ht]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    simp only [Set.Finite.mem_toFinset] at hx ⊢
    exact hsub hx
  · intro x _ _
    exact Nat.zero_le x

/-- Original `SUM_SET_IN_LE`: an element is at most the sum. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_IN_LE"]
theorem holSumSet_in_le {x : Nat} {s : Set Nat} (h : s.Finite ∧ x ∈ s) :
    x ≤ holSumSet s := by
  obtain ⟨hs, hx⟩ := h
  rw [holSumSet_finite hs]
  have hx' : x ∈ hs.toFinset := by simpa [Set.Finite.mem_toFinset] using hx
  exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx'

/-- Original `SUM_SET_DELETE`: deleting an element subtracts it when present. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_DELETE"]
theorem holSumSet_delete {s : Set Nat} (hs : s.Finite) (e : Nat) :
    holSumSet (s \ {e}) = if e ∈ s then holSumSet s - e else holSumSet s := by
  classical
  rw [holSumSet_finite (Set.Finite.sdiff (t := {e}) hs), holSumSet_finite hs,
    toFinset_sdiff_eq hs]
  by_cases he : e ∈ hs.toFinset
  · rw [ite_eq_left (by simpa [Set.Finite.mem_toFinset] using he)]
    have hsum := Finset.sum_erase_add hs.toFinset (fun y => y) he
    omega
  · rw [ite_eq_right (by simpa [Set.Finite.mem_toFinset] using he),
      Finset.erase_eq_of_notMem he]

/-- Original `SUM_SET_UNION`: the union sum counts the intersection twice. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "SUM_SET_UNION"]
theorem holSumSet_union {s t : Set Nat} (h : s.Finite ∧ t.Finite) :
    holSumSet (s ∪ t) = holSumSet s + holSumSet t - holSumSet (s ∩ t) := by
  obtain ⟨hs, ht⟩ := h
  have hst : (s ∪ t).Finite := hs.union ht
  have hint : (s ∩ t).Finite := ht.subset Set.inter_subset_right
  rw [holSumSet_finite hst, holSumSet_finite hs, holSumSet_finite ht,
    holSumSet_finite hint]
  rw [Set.Finite.toFinset_union hs ht hst, Set.Finite.toFinset_inter hs ht hint]
  have hsum := Finset.sum_union_inter (s₁ := hs.toFinset) (s₂ := ht.toFinset)
    (f := fun y => y)
  omega

/-- Original `SUM_SET_IN_LT`: an element strictly above a member bounds the sum
from above. -/
@[hol "cakeml/misc/miscScript.sml" "SUM_SET_IN_LT"]
theorem holSumSet_in_lt {s : Set Nat} {x y : Nat} (h : s.Finite ∧ x ∈ s ∧ y < x) :
    y < holSumSet s := by
  obtain ⟨hs, hx, hy⟩ := h
  exact Nat.lt_of_lt_of_le hy (holSumSet_in_le ⟨hs, hx⟩)

end Flapjack
