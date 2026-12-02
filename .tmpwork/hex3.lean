import Flapjack.Misc.NumToHexString
open Flapjack
open Flapjack.Basis.Pure.MlString

namespace Flapjack

private theorem holUnhex_lt_sixteen (c : HolChar) : holUnhex c < 16 := by
  simp only [holUnhex]
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · rw [if_pos h1]
    omega
  · rw [if_neg h1]
    by_cases h2 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      by_cases h3 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
      · rw [if_pos h3]
        omega
      · rw [if_neg h3]
        omega

end Flapjack
