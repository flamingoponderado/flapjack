import Mathlib.Data.List.Basic
example {α : Type} (n : Nat) (l : List α) (h : α) (hn : n < l.length) :
    (l.set n h).take n ++ h :: (l.set n h).drop (n + 1) = l.set n h := by
  rw [List.set_eq_take_append_cons_drop, if_pos hn]
  rw [List.take_set]
  rw [List.drop_set]
  rw [if_pos (by omega)]
  simp only [List.length_take]
  rw [List.set_eq_take_append_cons_drop, if_neg (by omega)]
