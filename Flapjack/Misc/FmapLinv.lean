module

public import Flapjack.Misc.FiniteMapApply
public import Flapjack.Misc.FiniteMapRange

@[expose] public section

/-!
# HOL `fmap_linv` (`cakeml/misc/miscScript.sml:1527`)

HOL's `fmap_linv f1 f2` says `f2` is the inverse map of `f1`: its domain is
the range of `f1`, and it sends each `FAPPLY f1 x` back to `x`.  Both `|->`
arguments use the canonical `HolFiniteMapExact` translation, recorded by the
`fmap_as_finite_support_relation` qualifier; the `Nonempty` instances render
HOL's total `FAPPLY` on its unspecified out-of-domain value, recorded by
`total_function_inhabitants`.
-/

namespace Flapjack

/-- HOL `fmap_linv_def` (`miscScript.sml:1527`): `f2` is the inverse of `f1`.
    `FAPPLY` is only ever applied inside `FDOM f1`, so `α` needs no
    inhabitancy instance. -/
@[hol "cakeml/misc/miscScript.sml" "fmap_linv_def"
  (fmap_as_finite_support_relation := [f1, f2])
  (total_function_inhabitants := [β])]
noncomputable def fmapLinv {α β : Type} [Nonempty β] (f1 : HolFiniteMapExact α β)
    (f2 : HolFiniteMapExact β α) : Prop :=
  f2.domain = holFrange f1 ∧
    ∀ x, x ∈ f1.domain → f2.lookup (holFapply f1 x) = some x

/-- HOL `fmap_linv_FAPPLY` (`miscScript.sml:1562`): an inverse map recovers the
    key of a defined entry.  Both maps are canonical finite-support carriers;
    the two instances are HOL's total `FAPPLY` renderings. -/
@[hol "cakeml/misc/miscScript.sml" "fmap_linv_FAPPLY"
  (fmap_as_finite_support_relation := [f, g])
  (total_function_inhabitants := [α, β])]
theorem fmapLinv_FAPPLY {α β : Type} [Nonempty α] [Nonempty β]
    (f : HolFiniteMapExact α β) (g : HolFiniteMapExact β α)
    (h : fmapLinv f g) (x : α) (hx : x ∈ f.domain) :
    holFapply g (holFapply f x) = x :=
  holFapply_of_lookup (h.2 x hx)

end Flapjack
