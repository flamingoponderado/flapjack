import Flapjack.Pancake.PanGlobals
#check @Nat.toDigitsCore
#check @Nat.digitChar
example : ∀ k, (Nat.digitChar k).toNat < 256 := by
  intro k
  unfold Nat.digitChar
  split
  · simp
    omega
  · simp
    omega
