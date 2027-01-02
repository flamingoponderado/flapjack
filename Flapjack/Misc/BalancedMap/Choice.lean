module

public import Flapjack.Misc.BalancedMap.KeySets

@[expose] public section

/-!
# HOL `CHOICE` rendering for balanced-map proofs

HOL's `CHOICE` (`CHOICE_DEF`) is total on every type, because HOL types are
inhabited.  Lean's `Classical.epsilon` needs the existence of an element of
the set; `holChoice` is the small wrapper used where a HOL statement invokes
`CHOICE` on a nonempty key class.  This is Flapjack infrastructure, not a
reviewed tag for `CHOICE`.
-/

namespace Flapjack.Misc.BalancedMap

/-- HOL `CHOICE`, rendered by `Classical.epsilon`.  HOL `CHOICE_DEF` fixes
only `s ≠ ∅ ⇒ CHOICE s ∈ s`; outside that condition HOL leaves the value
unspecified, matching the classical choice of a member.  The `Nonempty`
instance records the HOL type inhabitation that makes `CHOICE` total. -/
noncomputable def holChoice {α : Type} [Nonempty α] (s : Set α) : α :=
  Classical.epsilon (fun k => k ∈ s)

/-- `holChoice` selects a member of every nonempty set. -/
theorem holChoice_mem {α : Type} [Nonempty α] (s : Set α) (h : s.Nonempty) :
    holChoice s ∈ s := by
  unfold holChoice
  exact Classical.epsilon_spec h

end Flapjack.Misc.BalancedMap
