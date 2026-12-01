inductive P where | a | b (n : Nat)
def f (p : P) (s : Nat) : Nat := match p with | .a => s | .b n => s + n
example (p : P) (s : Nat) : f p s = s + 0 := by
  cases p with
  | a => simp only [f] at *
  | b n => simp only [f] at *
