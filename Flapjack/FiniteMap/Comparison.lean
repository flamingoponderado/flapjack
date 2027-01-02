module

public import Flapjack.FiniteMap.Toto

@[expose] public section

namespace Flapjack.FiniteMap.Comparison

/-- Original `resp_equiv_def` (`comparisonScript.sml:410-412`): a predicate
respects the comparator equivalence class in its key argument. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "resp_equiv_def"]
def respEquiv {α β γ : Type} (cmp : α → α → Ordering) (f : α → β → γ) : Prop :=
  ∀ k1 k2 v, cmp k1 k2 = .eq → f k1 v = f k2 v

/-- Original `resp_equiv2_def` (`comparisonScript.sml:414-416`): a key map
sends comparator-equivalent keys to comparator2-equivalent results. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "resp_equiv2_def"]
def respEquiv2 {α β : Type} (cmp : α → α → Ordering) (cmp2 : β → β → Ordering)
    (f : α → β) : Prop :=
  ∀ k1 k2, cmp k1 k2 = .eq → cmp2 (f k1) (f k2) = .eq

/-- Literal HOL comparator predicate. Equal may identify distinct keys; no
antisymmetry of key equality or total-order typeclass is imposed. The seven
universally quantified clauses retain their original order and directions. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "good_cmp_def"]
def goodCmp {κ : Type} (cmp : κ → κ → Ordering) : Prop :=
  (∀ x, cmp x x = .eq) ∧
  (∀ x y, cmp x y = .eq → cmp y x = .eq) ∧
  (∀ x y, cmp x y = .gt ↔ cmp y x = .lt) ∧
  (∀ x y z, cmp x y = .eq ∧ cmp y z = .lt → cmp x z = .lt) ∧
  (∀ x y z, cmp x y = .lt ∧ cmp y z = .eq → cmp x z = .lt) ∧
  (∀ x y z, cmp x y = .eq ∧ cmp y z = .eq → cmp x z = .eq) ∧
  (∀ x y z, cmp x y = .lt ∧ cmp y z = .lt → cmp x z = .lt)

/-- Original implication for an arbitrary comparator and arbitrary key type.
All seven good_cmp clauses are derived from the three original TotOrd clauses. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "TotOrder_imp_good_cmp"]
theorem totOrderImpGoodCmp {α : Type} (comparison : α → α → Ordering)
    (ordered : Flapjack.FiniteMap.Toto.totOrd comparison) : goodCmp comparison := by
  refine ⟨?_, ?_, ordered.2.1, ?_, ?_, ?_, ordered.2.2⟩
  · intro x
    exact (ordered.1 x x).mpr rfl
  · intro x y same
    exact (ordered.1 y x).mpr ((ordered.1 x y).mp same).symm
  · intro x y z premises
    have same := (ordered.1 x y).mp premises.1
    subst y
    exact premises.2
  · intro x y z premises
    have same := (ordered.1 y z).mp premises.2
    subst z
    exact premises.1
  · intro x y z premises
    exact (ordered.1 x z).mpr (((ordered.1 x y).mp premises.1).trans
      ((ordered.1 y z).mp premises.2))

/-- Original `num_cmp_def` (`HOL/src/finite_maps/comparisonScript.sml:69`): the
    numeric comparator, derived there from
    `ternaryComparisonsTheory.num_compare_def`, which tests equality first. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "num_cmp_def"]
def numCmp (n1 n2 : Nat) : Ordering :=
  if n1 = n2 then .eq else if n1 < n2 then .lt else .gt

/-- Original `num_cmp_thm` (`cakeml/misc/miscScript.sml`): the numeric
    comparator as a strict-order test, the shape it shares with
    `mlint$int_cmp`. -/
@[hol "cakeml/misc/miscScript.sml" "num_cmp_thm"]
theorem numCmp_thm (n1 n2 : Nat) :
    numCmp n1 n2 = if n1 < n2 then .lt else if n2 < n1 then .gt else .eq := by
  by_cases heq : n1 = n2
  · simp [numCmp, heq]
  · by_cases hlt : n1 < n2
    · simp [numCmp, heq, hlt]
    · have hgt : n2 < n1 := by omega
      simp [numCmp, heq, hlt, hgt]

private theorem numCmp_eq_iff (x y : Nat) : numCmp x y = .eq ↔ x = y := by
  by_cases h : x = y
  · simp [numCmp, h]
  · by_cases hlt : x < y
    · simp [numCmp, h, hlt]
    · simp [numCmp, h, hlt]

private theorem numCmp_lt_iff (x y : Nat) : numCmp x y = .lt ↔ x < y := by
  by_cases h : x = y
  · simp [numCmp, h]
  · by_cases hlt : x < y
    · simp [numCmp, h, hlt]
    · simp [numCmp, h, hlt]

private theorem numCmp_gt_iff (x y : Nat) : numCmp x y = .gt ↔ y < x := by
  by_cases h : x = y
  · simp [numCmp, h]
  · by_cases hlt : x < y
    · have hge : ¬ y < x := by omega
      simp [numCmp, h, hlt, hge]
    · have hgt : y < x := by omega
      simp [numCmp, h, hlt, hgt]

/-- Original `TotOrd_num_cmp`: the numeric comparator is a total order.
    Length note: the three helper lemmas above and this proof are about 4x the
    8-line HOL proof; the extra lines are the explicit numeric case splits on
    `n1 = n2`, `n1 < n2` and `n2 < n1` that HOL's `fs`/`simp` collapses. -/
@[hol "cakeml/misc/miscScript.sml" "TotOrd_num_cmp"]
theorem totOrd_numCmp : Flapjack.FiniteMap.Toto.totOrd numCmp := by
  refine ⟨numCmp_eq_iff, ?_, ?_⟩
  · intro x y
    rw [numCmp_gt_iff, numCmp_lt_iff]
  · intro x y z h
    obtain ⟨h1, h2⟩ := h
    rw [numCmp_lt_iff] at h1 h2 ⊢
    omega

/-- HOL `option_compare` (overloaded as `option_cmp` in comparisonScript):
    `NONE` sorts before `SOME`, and two present values compare by `cmp`. -/
@[hol "HOL/src/sort/ternaryComparisonsScript.sml" "option_compare_def"]
def optionCmp {α β : Type} (cmp : α → β → Ordering) : Option α → Option β → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some x, some y => cmp x y

/-- HOL `option_cmp2_def`: the reversed bound comparator, with `NONE` above
    `SOME`, used by the balanced-map restriction bounds. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "option_cmp2_def"]
def optionCmp2 {α β : Type} (cmp : α → β → Ordering) : Option α → Option β → Ordering
  | none, none => .eq
  | none, some _ => .gt
  | some _, none => .lt
  | some x, some y => cmp x y

end Flapjack.FiniteMap.Comparison
