import Mathlib.Data.List.Basic
#check @List.get_range
#check @List.get_eq_getElem
#check @List.length_range
#check @List.getElem?_range
example (n i : Nat) (h : i < n) : (List.range n).get ⟨i, by simpa using h⟩ = i := by
  simp [List.get_range]
