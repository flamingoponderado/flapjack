import Mathlib.Data.List.Basic
example {α : Type} (n : Nat) (l c1 c2 : List α) (h : n + c1.length + c2.length ≤ l.length) :
    List.take n (List.take (n + c1.length) l ++ c2) = List.take n l := by
  rw [List.take_append_of_le_length (by
    simp
    omega)]
  rw [List.take_take, Nat.min_eq_left (by omega)]
