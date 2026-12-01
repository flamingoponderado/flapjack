import Flapjack.Pancake.PanGlobals
open Flapjack.Pancake.PanLang
#check @Nat.toDigits
#check Nat.toDigits_eq_nil_iff
example (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.toNat < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits]
    sorry
