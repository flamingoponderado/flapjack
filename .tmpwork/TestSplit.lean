inductive R where
  | a (n : Nat) | b | c

def f : Option R → Option R
  | none => some (.a 1)
  | some (.a _) => some .b
  | some r => some r

def g (x : Option R) : Option R :=
  match h : f x with
  | some (.a n) => some .b
  | some r => some r
  | none => none

example (x : Option R) : ∀ n, g x ≠ some (.a n) := by
  rw [g]
  split
  · intro n h; simp at h
  · rename_i r hne heq
    intro n h
    exact hne n h
  · rename_i heq
    intro n h; simp at h
