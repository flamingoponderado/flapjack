module

public import Flapjack.Misc.FindIndex
public import Flapjack.Misc.LeastFrom
public import Flapjack.Misc.ListEl

@[expose] public section

/-! The `LEAST`-index form of the first-match search, over the reviewed
`holLeast` rendering and HOL's total `EL` as `holEl`. -/
namespace Flapjack.Misc

/-- A found first occurrence shifts the least index in a cons by one.  This
Flapjack helper connects the recursive offset to HOL's `LEAST`-style index
formula; it has no separate upstream declaration. -/
private theorem holLeast_cons_succ {α : Type} [Nonempty α] (h x : α) (t : List α)
    (hne : h ≠ x) (hmem : x ∈ t) :
    holLeast {k | x = holEl k (h :: t)} = holLeast {k | x = holEl k t} + 1 := by
  classical
  have hS : ({k : Nat | x = holEl k t}).Nonempty := by
    obtain ⟨k, hk⟩ := List.get_of_mem hmem
    exact ⟨k.val, hk.symm.trans (holEl_eq_getElem k.val t k.isLt).symm⟩
  have hL : holLeast {k : Nat | x = holEl k t} ∈ {k : Nat | x = holEl k t} := Nat.sInf_mem hS
  have hmemS' : holLeast {k : Nat | x = holEl k t} + 1 ∈ {k : Nat | x = holEl k (h :: t)} := by
    show x = holEl (holLeast {k : Nat | x = holEl k t} + 1) (h :: t)
    simpa [holEl] using hL
  have hupper :
      holLeast {k : Nat | x = holEl k (h :: t)} ≤ holLeast {k : Nat | x = holEl k t} + 1 :=
    Nat.sInf_le hmemS'
  have hlower :
      holLeast {k : Nat | x = holEl k t} + 1 ≤ holLeast {k : Nat | x = holEl k (h :: t)} := by
    apply le_csInf ⟨_, hmemS'⟩
    intro k hk
    cases k with
    | zero =>
      simp [holEl] at hk
      exact absurd hk.symm hne
    | succ m =>
      have hm : m ∈ {k : Nat | x = holEl k t} := by simpa [holEl] using hk
      have hle : holLeast {k : Nat | x = holEl k t} ≤ m := Nat.sInf_le hm
      omega
  omega

/-- Original `find_index_LEAST_EL`: a successful search returns the offset plus
    the least index at which the target occurs.  HOL's total `EL` is rendered by
    the reviewed `holEl`, so `α` carries the `Nonempty` instance recorded by the
    `total_function_inhabitants` qualifier. -/
@[hol "cakeml/misc/miscScript.sml" "find_index_LEAST_EL"
  (total_function_inhabitants := [α])]
theorem findIndex_leastEl {α : Type} [DecidableEq α] [Nonempty α]
    (ls : List α) (x : α) (n : Nat) :
    findIndex x ls n = if x ∈ ls then some (n + holLeast {k | x = holEl k ls}) else none := by
  classical
  induction ls generalizing n with
  | nil => simp [findIndex]
  | cons h t ih =>
    simp only [findIndex]
    by_cases hx : h = x
    · rw [ite_eq_left hx]
      have h0 : holLeast {k : Nat | x = holEl k (h :: t)} = 0 := by
        have hmem0 : (0 : Nat) ∈ {k : Nat | x = holEl k (h :: t)} := by
          show x = holEl 0 (h :: t)
          simp [holEl, holHd, hx]
        have hle : holLeast {k : Nat | x = holEl k (h :: t)} ≤ 0 := Nat.sInf_le hmem0
        omega
      rw [ite_eq_left (by simp [hx]), h0]
      simp
    · rw [ite_eq_right hx]
      by_cases hxt : x ∈ t
      · have hcons : x ∈ h :: t := List.mem_cons_of_mem h hxt
        rw [ite_eq_left hcons, ih (n + 1), ite_eq_left hxt]
        rw [holLeast_cons_succ h x t hx hxt]
        simp only [Option.some.injEq]
        omega
      · have hcons : x ∉ h :: t := by
          intro hmem
          rcases List.mem_cons.mp hmem with heq | hmem
          · exact hx heq.symm
          · exact hxt hmem
        rw [ite_eq_right hcons, ih (n + 1), ite_eq_right hxt]

end Flapjack.Misc
