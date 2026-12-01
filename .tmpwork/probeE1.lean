import Flapjack.Misc.BasicFacts
import Flapjack.Misc.Enumerate
import Flapjack.Misc.ListEl
import Mathlib.Data.List.Basic

@[expose] public section

namespace Flapjack

theorem alookupEnumerate {α : Type} [Nonempty α] (ls : List α) (k x : Nat) :
    List.lookup x (enumerate k ls) =
      if k ≤ x ∧ x < ls.length + k then some (holEl (x - k) ls) else none := by
  induction ls generalizing k with
  | nil =>
    rw [enumerate]
    simp
  | cons a as ih =>
    rw [enumerate, List.lookup_cons]
    simp only [List.length_cons]
    split
    · rename_i hbeq
      have hk : x = k := by
        rw [beq_iff_eq] at hbeq
        exact hbeq
      subst hk
      rw [if_pos (by omega)]
      rw [Nat.sub_self]
      rfl
    · rename_i hbeq
      have hne : x ≠ k := by
        simp at hbeq
        exact hbeq
      rw [ih (k + 1)]
      by_cases hcond : k ≤ x ∧ x < as.length + 1 + k
      · have h1 : k ≤ x := hcond.1
        have h2 : x < as.length + 1 + k := hcond.2
        have hcond2 : k + 1 ≤ x ∧ x < as.length + (k + 1) := ⟨by omega, by omega⟩
        rw [if_pos hcond2, if_pos hcond]
        rw [show x - k = (x - (k + 1)) + 1 by omega]
        rw [holEl_cons_succ]
      · have hcond2 : ¬ (k + 1 ≤ x ∧ x < as.length + (k + 1)) := by omega
        rw [if_neg hcond2, if_neg hcond]

theorem insertAtICons {α : Type} (n : Nat) (l : List α) (h : α) (t : List α)
    (hn : n + t.length < l.length) :
    insertAtI (h :: t) n l = (insertAtI t (n + 1) l).set n h := by
  have hlt : n < l.length := by omega
  have htake : l.take (n + 1) = l.take n ++ [l[n]'hlt] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    rfl
  unfold insertAtI
  rw [htake]
  simp only [List.append_assoc]
  rw [List.cons_append]
  rw [List.set_append]
  rw [if_neg (by simp)]
  rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [show n - n = 0 by omega]
  rw [show ([l[n]] : List α) ++ (t ++ List.drop (n + 1 + t.length) l) =
    l[n] :: (t ++ List.drop (n + 1 + t.length) l) from rfl]
  rw [List.set_cons_zero]
  simp only [List.length_cons]
  rw [show n + (t.length + 1) = n + 1 + t.length by omega]

private theorem enumerate_index_ge {α : Type} (k : Nat) :
    ∀ xs : List α, ∀ p ∈ enumerate k xs, k ≤ p.1
  | [], _, hmem => by simp at hmem
  | a :: as, p, hmem => by
      rw [enumerate, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Nat.le_refl k
      · have := enumerate_index_ge (k + 1) as p hmem
        omega

private theorem memEnumerateAux {α : Type} [Nonempty α] :
    ∀ (xs : List α) (k i : Nat) (e : α), i < xs.length →
      ((i + k, e) ∈ enumerate k xs ↔ holEl i xs = e) := by
  intro xs
  induction xs with
  | nil => intro k i e hi; simp at hi
  | cons a as ih =>
    intro k i e hi
    have henum : enumerate k (a :: as) = (k, a) :: enumerate (k + 1) as := by
      rw [enumerate]
    cases i with
    | zero =>
      rw [henum, List.mem_cons, Nat.zero_add]
      constructor
      · rintro (h | h)
        · have hea : e = a := (Prod.mk.inj h).2
          exact hea.symm
        · exact absurd (enumerate_index_ge (k + 1) as (k, e) h) (by omega)
      · intro h
        exact Or.inl (Prod.ext rfl h.symm)
    | succ j =>
      have hlt : j < as.length := by simpa using hi
      rw [henum, List.mem_cons]
      rw [show j + 1 + k = j + (k + 1) by omega]
      rw [show holEl (j + 1) (a :: as) = holEl j as by rw [holEl_cons_succ]]
      constructor
      · rintro (h | h)
        · have h1 : j + (k + 1) = k := (Prod.mk.inj h).1
          omega
        · exact (ih (k + 1) j e hlt).mp h
      · intro h
        exact Or.inr ((ih (k + 1) j e hlt).mpr h)

theorem memEnumerate {α : Type} [Nonempty α] (xs : List α) (i : Nat) (e : α)
    (hi : i < xs.length) : ((i, e) ∈ enumerate 0 xs ↔ holEl i xs = e) := by
  simpa using memEnumerateAux xs 0 i e hi

end Flapjack
