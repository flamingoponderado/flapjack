module

public import Flapjack.Misc.BalancedMap.Rotations
public import Flapjack.Misc.BalancedMap.Union
public import Flapjack.HolArb

@[expose] public section

/-!
Exact port of the pinned HOL balanced-map delete family
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:570-607`).

`deleteFindMax` and `deleteFindMin` return HOL's total `ARB` pair on `Tip`, so
each needs a `Nonempty` instance on both type parameters, rendered by the
reviewed `holArb`; `glue` and `delete` inherit those instances only through
those two definitions, so their qualifier is the reviewed transitive
`total_function_inhabitants` rendering recorded in AGENTS.md.  -/

namespace Flapjack.Misc.BalancedMap

/-- Exact port of HOL `deleteFindMax_def` (`balanced_mapScript.sml:570-577`):
    split off the rightmost binding, rebalancing leftwards, and return HOL's
    total `ARB` pair on `Tip`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "deleteFindMax_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def deleteFindMax {κ ν : Type} [Nonempty κ] [Nonempty ν] :
    Map κ ν → (κ × ν) × Map κ ν
  | .bin _ k x l .tip => ((k, x), l)
  | .bin _ k x l r =>
      let (km, r') := deleteFindMax r
      (km, balanceL k x l r')
  | .tip => (holArb (κ × ν), .tip)

/-- Exact port of HOL `deleteFindMin_def` (`balanced_mapScript.sml:579-586`):
    split off the leftmost binding, rebalancing rightwards, and return HOL's
    total `ARB` pair on `Tip`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "deleteFindMin_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def deleteFindMin {κ ν : Type} [Nonempty κ] [Nonempty ν] :
    Map κ ν → (κ × ν) × Map κ ν
  | .bin _ k x .tip r => ((k, x), r)
  | .bin _ k x l r =>
      let (km, l') := deleteFindMin l
      (km, balanceR k x l' r)
  | .tip => (holArb (κ × ν), .tip)

/-- Exact port of HOL `glue_def` (`balanced_mapScript.sml:588-598`): join two
    trees by moving the larger one's extreme binding into the other.  The
    instances come only through `deleteFindMax`/`deleteFindMin`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "glue_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def glue {κ ν : Type} [Nonempty κ] [Nonempty ν] :
    Map κ ν → Map κ ν → Map κ ν
  | .tip, r => r
  | l, .tip => l
  | l, r =>
      if size l > size r then
        let ((km, m), l') := deleteFindMax l
        balanceR km m l' r
      else
        let ((km, m), r') := deleteFindMin r
        balanceL km m l r'

/-- Exact port of HOL `delete_def` (`balanced_mapScript.sml:600-607`): remove
    the key equal under the comparator, gluing the two subtrees.  The instances
    come only through `glue`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "delete_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def delete {ι κ ν : Type} [Nonempty κ] [Nonempty ν]
    (cmp : ι → κ → Ordering) (k : ι) : Map κ ν → Map κ ν
  | .tip => .tip
  | .bin _ k' v l r =>
      match cmp k k' with
      | .lt => balanceR k' v (delete cmp k l) r
      | .gt => balanceL k' v l (delete cmp k r)
      | .eq => glue l r

end Flapjack.Misc.BalancedMap
