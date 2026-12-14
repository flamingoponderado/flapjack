module

public import Flapjack.Basis.Pure.MlString

@[expose] public section

/-!
# Pancake NEWS feature query

`cakeml/pancake/newsScript.sml` builds `feature_lines_tm` at theory-build time
from `NEWS.md`: it keeps the `<sub>` lines that name an *enabled* feature and
drops every feature that is later disabled (`cleanFeatures`).  `query_news`
then tests membership in that literal `mlstring list`.

`feature_lines_tm` is an ML value, not a declaration, so it has no HOL name to
tag.  The list below is printed from the real `newsTheory` by
`scripts/hol-probes/news_query_typed_probeScript.sml`, which captures the whole
`query_news_def` equation (and therefore the literal) in
`scripts/hol-probes/news_query_typed_probe.out`:

```
query_news s ⇔ MEM s [«varshifts»; «exndecls»; «add_with_carry»; «structs»;
  «inline»; «16bitshmem»; «shapedecls»; «shapechecks»; «globals»; «top»;
  «staticchecks»; «annots»; «emptyblocks»; «st»; «biw»; «32bitshmem»;
  «main_return»; «explore»; «mep»; «swcomp»; «andor»]
```

HOL's `MEM` is the `bool`-valued list membership, rendered by `decide`.
-/

namespace Flapjack

open Flapjack.Basis.Pure.MlString

/-- HOL `newsScript.sml`'s build-time `feature_lines_tm`, the enabled feature
    names lifted from `NEWS.md` and cleaned of later duplicates.  An ML value
    in HOL, so this transcription carries no `@[hol]` tag; the literal is
    pinned by `scripts/hol-probes/news_query_typed_probe.out`. -/
def newsFeatureLinesTm : List MlString :=
  [ofString "varshifts", ofString "exndecls", ofString "add_with_carry",
    ofString "structs", ofString "inline", ofString "16bitshmem",
    ofString "shapedecls", ofString "shapechecks", ofString "globals",
    ofString "top", ofString "staticchecks", ofString "annots",
    ofString "emptyblocks", ofString "st", ofString "biw",
    ofString "32bitshmem", ofString "main_return", ofString "explore",
    ofString "mep", ofString "swcomp", ofString "andor"]

/-- Original `query_news_def` (`cakeml/pancake/newsScript.sml:77-80`):
    `query_news s = MEM s feature_lines_tm`, over the pinned literal list
    above.  HOL's `MEM` is `bool`-valued, rendered by `decide`. -/
@[hol "cakeml/pancake/newsScript.sml" "query_news_def"]
def queryNews (s : MlString) : Bool :=
  decide (s ∈ newsFeatureLinesTm)

end Flapjack
