import Mathlib.Data.List.Basic
example (k n : Nat) (f : Nat → Bool) :
    List.lookup k [(n, f n)] = if (k == n) = true then some (f n) else none := by
  rw [List.lookup_singleton]
example (k n : Nat) (f : Nat → Bool) :
    List.lookup k ([(n, f n)] : List (Nat × Bool)) = if (k == n) = true then some (f n) else none := by
  simp only [List.lookup_singleton]
example (n : Nat) (x : Bool) (xs : List Bool) (h : n < xs.length) :
    List.reverse (List.take (n + 1) (List.reverse (x :: xs))) =
      List.reverse (List.take (n + 1) (List.reverse xs)) := by
  rw [List.reverse_cons, List.take_append_of_le_length (by simp only [List.length_reverse]; omega)]
