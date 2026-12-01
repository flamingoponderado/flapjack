import Flapjack.Pancake.PanGlobals
#check @Char.toNat_ofNat
#check @Char.ofNat_toNat
#check @Nat.digitChar_eq
example (k : Nat) (h : k < 10) : (Nat.digitChar k).toNat = 48 + k := by
  simp [Nat.digitChar, h]
example (k : Nat) (h : 10 ≤ k) (h2 : k < 36) : (Nat.digitChar k).toNat = 87 + k := by
  simp [Nat.digitChar, h, h2]
