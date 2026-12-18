module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
# HOL `pred_set` disjointness

Counterparts for `DISJOINT_DEF` and `IN_DISJOINT`
(`HOL/src/pred_set/src/pred_setScript.sml:830-838`).  HOL's sets are
predicates; Lean's are `Set α`, so `s INTER t` is `s ∩ t` and `EMPTY` is `∅`.
The empty intersection is stated as an equality, matching HOL's `=` rather
than Cake's `BEq`, and `IN_DISJOINT` keeps HOL's negated existential.
-/

namespace Flapjack

/-- Original `DISJOINT_DEF`: two sets are disjoint when their intersection is
    the empty set. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "DISJOINT_DEF"]
def holDisjoint {α : Type} (s t : Set α) : Prop := s ∩ t = ∅

/-- Original `IN_DISJOINT`: disjointness is the absence of a common element. -/
@[hol "HOL/src/pred_set/src/pred_setScript.sml" "IN_DISJOINT"]
theorem inDisjoint {α : Type} (s t : Set α) :
    holDisjoint s t ↔ ¬ ∃ x, x ∈ s ∧ x ∈ t := by
  rw [holDisjoint, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨x, hx⟩
    exact h x hx
  · intro h x hx
    exact h ⟨x, hx⟩

end Flapjack
