import Flapjack.Pancake.PanGlobals
open Flapjack.Pancake.PanLang
example (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.toNat < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits]
    split
    · rename_i h
      intro c hc
      simp at hc
      subst hc
      simp [Nat.digitChar]
      omega
    · rename_i h
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih _ (by omega) c hc
      · subst hc
        simp [Nat.digitChar]
        omega
