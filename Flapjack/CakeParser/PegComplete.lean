module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Basic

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

/-- Original `FST_EQ`: a pair's first component equals `x` exactly when the pair
    is `(x, y)` for some `y`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_EQ"]
theorem fstEq {α β : Type} (p : α × β) (x : α) :
    p.1 = x ↔ ∃ y, p = (x, y) := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_IN`: membership of a pair's first component. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_IN"]
theorem fstIn {α β : Type} (p : α × β) (s : Set α) :
    p.1 ∈ s ↔ ∃ tk l, p = (tk, l) ∧ tk ∈ s := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_NOTIN`: non-membership of a pair's first component. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_NOTIN"]
theorem fstNotIn {α β : Type} (p : α × β) (s : Set α) :
    p.1 ∉ s ↔ ∃ tk l, p = (tk, l) ∧ tk ∉ s := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `disjImpI` (source-local): a disjunction with a negated left side is
    the implication. HOL's bool formulas are rendered as Lean Props. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "disjImpI"]
theorem disjImpI (p q : Prop) : (¬p ∨ q) ↔ (p → q) := by
  constructor
  · intro h hp
    cases h with
    | inl hn => exact absurd hp hn
    | inr hq => exact hq
  · intro h
    by_cases hp : p
    · exact Or.inr (h hp)
    · exact Or.inl hp

/-- Original `elim_det` (source-local): a predicate that holds exactly at `y`
    holds at `y`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "elim_det"]
theorem elimDet {α : Type} (P : α → Prop) (y : α) (h : ∀ x, P x ↔ x = y) : P y := by
  rw [h y]

/-- Original `pmap_EQ`: the pair map `f ## g` inverts on components. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "pmap_EQ"]
theorem pmapEq {α β γ δ : Type} (x : γ) (y : δ) (f : α → γ) (g : β → δ)
    (p : α × β) :
    (x, y) = Prod.map f g p ↔ ∃ x0 y0, p = (x0, y0) ∧ x = f x0 ∧ y = g y0 := by
  obtain ⟨p1, p2⟩ := p
  simp only [Prod.map]
  constructor
  · intro h
    injection h with hx hy
    exact ⟨p1, p2, rfl, hx, hy⟩
  · rintro ⟨x0, y0, h1, hx, hy⟩
    cases h1
    exact Prod.ext hx hy

end Flapjack.CakeParser
