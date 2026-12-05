module

public import Flapjack.HolRef

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

Only the pair and list helpers that need no PEG machinery are ported here; the
`peg`/`ptree` statements of that script wait on the remaining pegComplete
prerequisites. -/
namespace Flapjack.CakeParser

/-- Original `ALL_FST_NEQ`: a pair never equals `(x, y)` for any `y` exactly
    when its first component differs from `x`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ALL_FST_NEQ"]
theorem allFstNeq {α β : Type} (p : α × β) (x : α) :
    (∀ y, p ≠ (x, y)) ↔ ∃ x0 y, p = (x0, y) ∧ x0 ≠ x := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_NEQ`: the first component differs from `x` exactly when the
    pair is `(x0, y)` with `x0 ≠ x`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_NEQ"]
theorem fstNeq {α β : Type} (p : α × β) (x : α) :
    p.1 ≠ x ↔ ∃ x0 y, p = (x0, y) ∧ x0 ≠ x := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `MAP_EQ_CONS` (source-local): a mapped list is a cons exactly when
    the source is a cons with matching head and mapped tail. This is HOL's
    `MAP_EQ_CONS` restated over the same variable order. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "MAP_EQ_CONS"]
theorem mapEqCons {α β : Type} (f : α → β) (l : List α) (h : β) (t : List β) :
    List.map f l = h :: t ↔ ∃ h0 t0, l = h0 :: t0 ∧ f h0 = h ∧ List.map f t0 = t :=
  List.map_eq_cons_iff

/-- Original `elim_disjineq` (source-local): a disjunction with an inequality is
    the implication from equality. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "elim_disjineq"]
theorem elimDisjIneq {α : Type} (p : Prop) (x y : α) :
    (p ∨ x ≠ y) ↔ (x = y → p) := by
  by_cases h : x = y
  · simp [h]
  · simp [h]

end Flapjack.CakeParser
