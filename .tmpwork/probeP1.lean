import Flapjack.Pancake.PanGlobals
open Flapjack.Pancake.PanLang
example (n : Nat) : NameRanged (toString n) := by
  unfold NameRanged
  intro c hc
  have hmem : c ∈ (Nat.repr n).toList := hc
  -- try to use digit bounds
  sorry
#check Nat.toDigits
#check Nat.repr
