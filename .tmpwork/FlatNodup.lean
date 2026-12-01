module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic

#check @List.nodup_flatten
#check @List.pairwise_iff_getElem
#check @List.disjoint_left

@[expose] public section

namespace Flapjack

example {α : Type} (l : List (List α)) :
    l.flatten.Nodup ↔
      (∀ l0, l0 ∈ l → l0.Nodup) ∧
        ∀ (i j : Nat) (h : i < j ∧ j < l.length) (e : α),
          e ∈ l[i]'(Nat.lt_trans h.1 h.2) → e ∉ l[j]'h.2 := by
  rw [List.nodup_flatten]
  constructor
  · rintro ⟨hnd, hpw⟩
    refine ⟨hnd, ?_⟩
    intro i j h e hei
    exact (List.pairwise_iff_getElem.mp hpw i j (Nat.lt_trans h.1 h.2) h.2 h.1) hei
  · rintro ⟨hnd, hidx⟩
    refine ⟨hnd, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_left]
    intro e hei
    exact hidx i j ⟨hij, hj⟩ e hei

end Flapjack
