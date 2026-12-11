module

public import Flapjack.Misc.Sptree.ToAList

@[expose] public section

/-! The `miscScript.sml` copy of `ALL_DISTINCT_MAP_FST_toSortedAList`.

The statement is the same as the `sptreeScript.sml` row already ported in
`Flapjack/Misc/Sptree/ToAList.lean`; the misc script carries its own duplicate,
so this module holds a second tagged declaration (in its own namespace and
file) rather than a second `@[hol]` attribute on one declaration. -/

namespace Flapjack.Misc

/-- Original `ALL_DISTINCT_MAP_FST_toSortedAList` (`miscScript.sml:4304`): the
    misc copy of the sptree lemma states the same distinct-key property. -/
@[hol "cakeml/misc/miscScript.sml" "ALL_DISTINCT_MAP_FST_toSortedAList"]
theorem sptAllDistinctMapFstToSortedAList {α : Type} (t : Spt α) :
    ((sptToSortedAList t).map Prod.fst).Nodup :=
  Flapjack.sptAllDistinctMapFstToSortedAList t

end Flapjack.Misc
