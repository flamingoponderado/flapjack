inductive R where
  | a | b : Nat → R

def f : Nat → Bool := fun n => n = 3

example (x : Option R) (h : (match x with
    | none => (0, 0)
    | some (R.a) => (1, 1)
    | some (R.b n) => (if f n = true then (2, 2) else (3, 3))) = (7, 7)) :
    True := by
  have hf : f 5 = true ↔ 5 = 3 := Iff.rfl
  rw [show x = some (R.b 5) from by sorry] at h
  rw [← hf] at h
  trivial
