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

`leastFrom_thm` is ported but untagged: the pinned probe set carries no typed
capture for it.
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
  · rw [dif_pos h]
    congr 1
    apply Set.ext
    intro x
    exact ⟨fun hp => ⟨hp, Nat.zero_le x⟩, fun hq => hq.1⟩
  · rw [dif_neg h]

/-- HOL `least_from_thm` (`miscScript.sml:982`): `least_from` is the recursion
    `P n → n`, otherwise `least_from P (n+1)`.

    Tag withheld: the pinned probe set has no typed capture for this
    declaration, so no manifest row can be added. -/
theorem leastFrom_thm (P : Nat → Prop) (n : Nat) :
    leastFrom P n = if P n then n else leastFrom P (n + 1) := by
  classical
  unfold leastFrom
  by_cases hPn : P n
  · have hex : ∃ x, P x ∧ n ≤ x := ⟨n, hPn, Nat.le_refl n⟩
    rw [dif_pos hex, if_pos hPn]
    have hmem : n ∈ {x : Nat | P x ∧ n ≤ x} := ⟨hPn, Nat.le_refl n⟩
    have hle : holLeast {x : Nat | P x ∧ n ≤ x} ≤ n := Nat.sInf_le hmem
    have hge : n ≤ holLeast {x : Nat | P x ∧ n ≤ x} :=
      le_csInf ⟨n, hmem⟩ (fun y hy => hy.2)
    exact Nat.le_antisymm hle hge
  · rw [if_neg hPn]
    by_cases hx : ∃ x, P x ∧ n ≤ x
    · have hx' : ∃ x, P x ∧ (n + 1) ≤ x := by
        obtain ⟨x, hp, hle⟩ := hx
        rcases Nat.eq_or_lt_of_le hle with he | hlt
        · exact absurd (he ▸ hp) hPn
        · exact ⟨x, hp, by omega⟩
      rw [dif_pos hx, dif_pos hx']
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
      rw [dif_neg hx, dif_neg hx']

end Flapjack
