def fx (old : Nat) (r : Option Nat) (s : Nat) : Option Nat × Nat :=
  (r, if old < s then old else s)

example (A B C : Nat) (D : Nat → Nat) (st : Nat) (r : Option Nat) (res : Nat) :
    (match _hb : fx 3 r st with
     | (none, x) => A
     | (some 0, x) => B
     | (r, x) => D (r.getD 0)) = D 5 := by
  cases r with
  | none =>
      simp only [fx] at *
  | some v =>
      cases v with
      | zero => simp only [fx] at *
      | succ k => simp only [fx] at *
