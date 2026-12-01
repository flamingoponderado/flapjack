module

public import Flapjack.FiniteMap.Exact
public import Flapjack.HolRef

@[expose] public section

/-!
# HOL `fmap_update` (`cakeml/misc/miscScript.sml:4432`)

`fmap_update f k v = f |+ (k, v)` is HOL `FUPDATE` (`|+`) at the canonical
finite-support carrier. HOL's key equality is Lean `DecidableEq`, so the
polymorphic key type is preserved with no `BEq`/`LawfulBEq` side condition.
The standalone `fmap_as_finite_support_result` qualifier records that this
declaration's own input and result carriers are the canonical
`HolFiniteMapExact` translation of HOL `α |-> β`, justified by the same-module
lookup witness.
-/

namespace Flapjack

/-- Original `fmap_update_def`: HOL `FUPDATE` (`|+`) on the finite-support
carrier. -/
@[hol "cakeml/misc/miscScript.sml" "fmap_update_def" (fmap_as_finite_support_result)]
def fmapUpdate {α β : Type} [DecidableEq α] (f : HolFiniteMapExact α β) (k : α)
    (v : β) : HolFiniteMapExact α β :=
  f.updateEq (k, v)

/-- Checked lookup witness for the `fmap_as_finite_support_result` translation:
    the finite-map `fmap_update` agrees pointwise with the raw HOL-shaped
    `FUPDATE_HOL` clause. -/
theorem holFmapAsFiniteSupportResultWitness_fmapUpdate {α β : Type} [DecidableEq α]
    (f : HolFiniteMapExact α β) (k : α) (v : β) :
    (fmapUpdate f k v).lookup = FUPDATE_HOL f.lookup (k, v) := rfl

end Flapjack
