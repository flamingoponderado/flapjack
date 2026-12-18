module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
# HOL `set_relation` `domain`, `range` and `rrestrict`

Exact ports of the pinned original HOL `src/pred_set/src/set_relationScript.sml`
(lines 35-88). HOL's relations `:'a # 'a -> bool` are sets of pairs; the set
idiom (`IN`, `SUBSET`, `∩`, `{}`) is kept, so `r : Set (α × α)` (Mathlib's
`Set` is the predicate `α × α → Prop`, i.e. HOL's `'a # 'a -> bool`).
-/

namespace Flapjack

/-- Exact HOL `domain_def`: `domain r = {x | ?y. (x, y) IN r}`.
The typed capture shows two independent type variables `α β`
(`r :α # β -> bool`, result `:α -> bool`). -/
@[hol "HOL/src/pred_set/src/set_relationScript.sml" "domain_def"]
def holDomain {α β : Type} (r : Set (α × β)) : Set α := {x | ∃ y, (x, y) ∈ r}

/-- Exact HOL `range_def`: `range r = {y | ?x. (x, y) IN r}`.
The typed capture shows two independent type variables `α β`
(`r :α # β -> bool`, result `:β -> bool`). -/
@[hol "HOL/src/pred_set/src/set_relationScript.sml" "range_def"]
def holRange {α β : Type} (r : Set (α × β)) : Set β := {y | ∃ x, (x, y) ∈ r}

/-- Exact HOL `rrestrict_def`:
`rrestrict r s = {(x, y) | (x, y) IN r /\ x IN s /\ y IN s}`. -/
@[hol "HOL/src/pred_set/src/set_relationScript.sml" "rrestrict_def"]
def holRRestrict {α : Type} (r : Set (α × α)) (s : Set α) : Set (α × α) :=
  {(x, y) | (x, y) ∈ r ∧ x ∈ s ∧ y ∈ s}

/-- Exact HOL `domain_rrestrict_subset`: `domain (rrestrict r s) ⊆ domain r ∩ s`. -/
@[hol "cakeml/misc/miscScript.sml" "domain_rrestrict_subset"]
theorem domainRRestrictSubset {α : Type} (r : Set (α × α)) (s : Set α) :
    holDomain (holRRestrict r s) ⊆ holDomain r ∩ s := by
  intro x hx
  simp only [holDomain, holRRestrict, Set.mem_ofPred_eq, Set.mem_inter_iff] at hx ⊢
  obtain ⟨y, hy, hxs, -⟩ := hx
  exact ⟨⟨y, hy⟩, hxs⟩

/-- Exact HOL `range_rrestrict_subset`: `range (rrestrict r s) ⊆ range r ∩ s`. -/
@[hol "cakeml/misc/miscScript.sml" "range_rrestrict_subset"]
theorem rangeRRestrictSubset {α : Type} (r : Set (α × α)) (s : Set α) :
    holRange (holRRestrict r s) ⊆ holRange r ∩ s := by
  intro y hy
  simp only [holRange, holRRestrict, Set.mem_ofPred_eq, Set.mem_inter_iff] at hy ⊢
  obtain ⟨x, hx, -, hys⟩ := hy
  exact ⟨⟨x, hx⟩, hys⟩

end Flapjack
