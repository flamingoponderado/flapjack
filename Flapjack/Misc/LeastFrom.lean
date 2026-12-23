module

public import Flapjack.HolRef
public import Mathlib.Tactic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# HOL `least_from` (`cakeml/misc/miscScript.sml:972`)

`least_from P n` is the least `x ≥ n` satisfying `P`; when no such `x` exists it
falls back to `$LEAST P`, the least `x` with `P x`.

HOL's `$LEAST` is the choice operator on a `num` set: `$LEAST s` is *some* least
element of `s`, and is unspecified (`ARB`-like) when `s` is empty.  `holLeast`
renders it as the set infimum `sInf`, which is exactly HOL's least element on
every nonempty set and picks `0` on the empty set — the chosen concretisation of
HOL's unspecified value, as for the `ARB` completions elsewhere in the port.
The two tagged rows are therefore `reviewed_exact` with this rendering recorded
in the reviewer note (the same precedent used for the `HolLList` carrier).

`leastFrom_thm` is tagged `reviewed_exact` as well; its typed capture
`least_from_thm_typed` records the same `num -> bool` predicate rendered as
`Nat → Prop`.
-/

namespace Flapjack

open Classical

attribute [local instance] Classical.propDecidable

/-- HOL `$LEAST` (`num set → num`), rendered as the set infimum.  On a nonempty
    set this is HOL's least element; on the empty set it is `0`, the chosen
    concretisation of HOL's unspecified result.  Flapjack-only: HOL's `LEAST`
    lives in `numTheory`, which the pinned probe set does not capture. -/
noncomputable def holLeast (s : Set Nat) : Nat := sInf s

/-- HOL `least_from_def` (`miscScript.sml:972`): the least `x ≥ n` with `P x`,
    or `$LEAST P` when there is none. -/
@[hol "cakeml/misc/miscScript.sml" "least_from_def"]
noncomputable def leastFrom (P : Nat → Prop) (n : Nat) : Nat :=
  if _h : ∃ x, P x ∧ n ≤ x then holLeast {x | P x ∧ n ≤ x} else holLeast {x | P x}

/-- HOL `LEAST_thm` (`miscScript.sml:976`): `least_from P 0` is `$LEAST P`. -/
@[hol "cakeml/misc/miscScript.sml" "LEAST_thm"]
theorem leastThm (P : Nat → Prop) : holLeast {x | P x} = leastFrom P 0 := by
  classical
  unfold leastFrom
  by_cases h : ∃ x, P x ∧ 0 ≤ x
  · rw [dite_eq_left h]
    congr 1
    apply Set.ext
    intro x
    exact ⟨fun hp => ⟨hp, Nat.zero_le x⟩, fun hq => hq.1⟩
  · rw [dite_eq_right h]

/-- HOL `least_from_thm` (`miscScript.sml:982`): `least_from` is the recursion
    `P n → n`, otherwise `least_from P (n+1)`. -/
@[hol "cakeml/misc/miscScript.sml" "least_from_thm"]
theorem leastFrom_thm (P : Nat → Prop) (n : Nat) :
    leastFrom P n = if P n then n else leastFrom P (n + 1) := by
  classical
  unfold leastFrom
  by_cases hPn : P n
  · have hex : ∃ x, P x ∧ n ≤ x := ⟨n, hPn, Nat.le_refl n⟩
    rw [dite_eq_left hex, ite_eq_left hPn]
    have hmem : n ∈ {x : Nat | P x ∧ n ≤ x} := ⟨hPn, Nat.le_refl n⟩
    have hle : holLeast {x : Nat | P x ∧ n ≤ x} ≤ n := Nat.sInf_le hmem
    have hge : n ≤ holLeast {x : Nat | P x ∧ n ≤ x} :=
      le_csInf ⟨n, hmem⟩ (fun y hy => hy.2)
    exact Nat.le_antisymm hle hge
  · rw [ite_eq_right hPn]
    by_cases hx : ∃ x, P x ∧ n ≤ x
    · have hx' : ∃ x, P x ∧ (n + 1) ≤ x := by
        obtain ⟨x, hp, hle⟩ := hx
        rcases Nat.eq_or_lt_of_le hle with he | hlt
        · exact absurd (he ▸ hp) hPn
        · exact ⟨x, hp, by omega⟩
      rw [dite_eq_left hx, dite_eq_left hx']
      congr 1
      apply Set.ext
      intro x
      constructor
      · rintro ⟨hp, hle⟩
        refine ⟨hp, ?_⟩
        rcases Nat.eq_or_lt_of_le hle with he | hlt
        · exact absurd (he ▸ hp) hPn
        · omega
      · rintro ⟨hp, hle⟩
        exact ⟨hp, by omega⟩
    · have hx' : ¬ ∃ x, P x ∧ (n + 1) ≤ x := by
        intro h
        obtain ⟨x, hp, hle⟩ := h
        exact hx ⟨x, hp, by omega⟩
      rw [dite_eq_right hx, dite_eq_right hx']

/-- HOL `SUC_LEAST` (`miscScript.sml:1502`): the successor of the least `P`
value is the least positive value whose predecessor satisfies `P`.  HOL's
`$LEAST` and `PRE` render as `holLeast` and truncated subtraction, the same
conventions as `leastFrom` and `least_from_thm`. -/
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
