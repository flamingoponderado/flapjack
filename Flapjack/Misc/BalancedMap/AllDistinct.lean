module

public import Flapjack.Misc.BalancedMap.Core

@[expose] public section

/-!
# Balanced-map `all_distinct_up_to`

Counterpart of `all_distinct_up_to_def` in
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:176-180`.
-/

namespace Flapjack.Misc.BalancedMap

/-- HOL `all_distinct_up_to_def`: no later key is comparator-equivalent to an
earlier key.  HOL's Boolean `T`/`∧`/`¬MEM` render as `True`/`∧`/not-membership.
Length note: HOL is 5 lines (176-180); Lean is 6 lines (under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "all_distinct_up_to_def"]
def allDistinctUpTo {α : Type} (cmp : α → α → Ordering) : List α → Prop
  | [] => True
  | k :: t => (∀ k', cmp k k' = .eq → k' ∉ t) ∧ allDistinctUpTo cmp t

end Flapjack.Misc.BalancedMap
