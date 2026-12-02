import Flapjack.Misc.FindIndex
import Flapjack.Misc.LeastFrom
import Flapjack.Misc.ListEl

namespace Flapjack.Misc

open Flapjack

private theorem holLeast_cons_succ {α : Type} [Nonempty α] (h x : α) (t : List α)
    (hne : h ≠ x) (hmem : x ∈ t) :
    holLeast {k | x = holEl k (h :: t)} = holLeast {k | x = holEl k t} + 1 := by
  classical
  unfold holLeast
  have hS : ({k : Nat | x = holEl k t}).Nonempty := by
    obtain ⟨k, hk⟩ := List.get_of_mem hmem
    exact ⟨k.val, hk.symm.trans (holEl_eq_getElem k.val t k.isLt).symm⟩
  have hmemS' : x = holEl (holLeast {k | x = holEl k t} + 1) (h :: t) := by
    have hL : x = holEl (holLeast {k | x = holEl k t}) t := Nat.sInf_mem hS
    simpa [holEl] using hL
  have hupper : holLeast {k | x = holEl k (h :: t)} ≤ holLeast {k | x = holEl k t} + 1 :=
    Nat.sInf_le hmemS'
  have hlower : holLeast {k | x = holEl k t} + 1 ≤ holLeast {k | x = holEl k (h :: t)} := by
    apply le_csInf ⟨holLeast {k | x = holEl k t} + 1, hmemS'⟩
    intro k hk
    cases k with
    | zero =>
      simp [holEl] at hk
      exact absurd hk.symm hne
    | succ m =>
      have hm : m ∈ {k : Nat | x = holEl k t} := by simpa [holEl] using hk
      have := Nat.sInf_le hm
      omega
  omega

@[hol "cakeml/misc/miscScript.sml" "find_index_LEAST_EL"
  (total_function_inhabitants := [α])]
theorem findIndex_leastEl {α : Type} [DecidableEq α] [Nonempty α]
    (ls : List α) (x : α) (n : Nat) :
    findIndex x ls n = if x ∈ ls then some (n + holLeast {k | x = holEl k ls}) else none := by
  classical
  unfold holLeast
  induction ls generalizing n with
  | nil => simp [findIndex]
  | cons h t ih =>
    simp only [findIndex]
    by_cases hx : h = x
    · rw [if_pos hx]
      have h0 : holLeast {k | x = holEl k (h :: t)} = 0 := by
        have hmem0 : 0 ∈ {k : Nat | x = holEl k (h :: t)} := by
          simp [holEl, holHd, hx]
        have := Nat.sInf_le hmem0
        omega
      rw [if_pos (by simp [hx]), h0]
      simp
    · rw [if_neg hx]
      by_cases hxt : x ∈ t
      · have hcons : x ∈ h :: t := List.mem_cons_of_mem h hxt
        rw [if_pos hcons, ih (n + 1), if_pos hxt]
        rw [holLeast_cons_succ h x t hx hxt]
        omega
      · have hcons : x ∉ h :: t := by
          intro hmem
          rcases List.mem_cons.mp hmem with heq | hmem
          · exact hx heq.symm
          · exact hxt hmem
        rw [if_neg hcons, ih (n + 1), if_neg hxt]

end Flapjack.Misc
