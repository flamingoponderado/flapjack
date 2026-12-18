module

public import Flapjack.Misc.BalancedMap.Insert

@[expose] public section

/-!
# Balanced-map construction from an association list

Counterpart of `fromList_def`
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:809-811`):
`fromList cmp l = FOLDR (λ(k,v) t. insert cmp k v t) empty l`.  HOL's `FOLDR`
is a right fold, which Lean writes as `List.foldr`; later entries are inserted
first, so an earlier entry wins at a shared key.
-/

namespace Flapjack.Misc.BalancedMap

/-- Exact port of HOL `fromList_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "fromList_def"]
def fromList {κ ν : Type} (cmp : κ → κ → Ordering) (entries : List (κ × ν)) :
    Map κ ν :=
  entries.foldr (fun entry tree => insert cmp entry.1 entry.2 tree) empty

end Flapjack.Misc.BalancedMap
