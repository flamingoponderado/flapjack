import Flapjack.Misc.LeastFrom

namespace Flapjack

@[hol "cakeml/misc/miscScript.sml" "SUC_LEAST"]
theorem sucLeast (x : Nat) (P : Nat → Prop) (hP : P x) :
    Nat.succ (holLeast {y | P y}) = holLeast {y | 0 < y ∧ P (y - 1)} := by
  classical
  have hne : ({y : Nat | P y}).Nonempty := ⟨x, hP⟩
  have hkP : P (holLeast {y | P y}) := Nat.sInf_mem hne
  have hmin : ∀ y, P y → holLeast {y | P y} ≤ y := fun y hy => Nat.sInf_le hy
  have hmem : Nat.succ (holLeast {y | P y}) ∈ {y : Nat | 0 < y ∧ P (y - 1)} := by
    refine ⟨Nat.succ_pos _, ?_⟩
    simpa using hkP
  have h1 : holLeast {y : Nat | 0 < y ∧ P (y - 1)} ≤ Nat.succ (holLeast {y | P y}) :=
    Nat.sInf_le hmem
  have h2 : Nat.succ (holLeast {y | P y}) ≤ holLeast {y : Nat | 0 < y ∧ P (y - 1)} := by
    apply le_csInf ⟨Nat.succ (holLeast {y | P y}), hmem⟩
    rintro m ⟨hpos, hPm⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have := hmin m' hPm
    omega
  omega

end Flapjack
