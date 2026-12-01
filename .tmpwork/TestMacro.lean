macro "splitAllAt" h:ident : tactic =>
  `(tactic|
    all_goals (try (split at $h))
    all_goals (try (split at $h))
    all_goals (try (split at $h)))

example (b c : Bool) (A B C D : Option Nat) (s : Nat) :
    ((if b = true then (if c = true then (A, s) else (B, s)) else (C, s))).1 ≠ some 3 := by
  splitAllAt dummy
