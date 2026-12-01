inductive P where
  | skip
  | ite (c : Nat) (t e : P)
  | break (n : Nat)
  | return (v : Nat)

def f : P → Nat
  | .skip => 0
  | .ite c _ _ => c
  | .break n => n
  | .return v => v

example (p : P) : f p = f p := by
  cases p with
  | skip => rfl
  | «ite» c right t e => rfl
  | «break» n => rfl
  | «return» v => rfl
