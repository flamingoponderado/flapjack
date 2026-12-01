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

/-- HOL `fmap_linv_unique` (`miscScript.sml:1532`): a map has at most one
    inverse, so two inverses of `f` are equal.  Both inverse maps are canonical
    finite-support carriers.

    Tag withheld: the statement's `[Nonempty β]` instance is required by
    `fmapLinv`'s rendering of HOL's total `FAPPLY`, but this statement does not
    mention `FAPPLY` itself, so `total_function_inhabitants` cannot be attached
    (the checker requires the declaration's own source to use a reviewed
    total-function rendering), while the instance alone requires that
    qualifier.  The two qualifier rules are mutually unsatisfiable here. -/
theorem fmapLinv_unique {α β : Type} [Nonempty β]
    (f : HolFiniteMapExact α β) (f1 : HolFiniteMapExact β α)
    (f2 : HolFiniteMapExact β α)
    (h1 : fmapLinv f f1) (h2 : fmapLinv f f2) : f1 = f2 := by
  have hfun : f1.lookup = f2.lookup := by
    funext k
    by_cases hk : ∃ x, x ∈ f.domain ∧ holFapply f x = k
    · obtain ⟨x, hx, rfl⟩ := hk
      rw [h1.2 x hx, h2.2 x hx]
    · have hk1 : f1.lookup k = none := by
        by_contra hne
        have hmem : k ∈ f1.domain := hne
        rw [h1.1] at hmem
        simp only [holFrange] at hmem
        exact hk hmem
      have hk2 : f2.lookup k = none := by
        by_contra hne
        have hmem : k ∈ f2.domain := hne
        rw [h2.1] at hmem
        simp only [holFrange] at hmem
        exact hk hmem
      rw [hk1, hk2]
  cases f1 with
  | mk l1 s1 =>
    cases f2 with
    | mk l2 s2 =>
      simp only at hfun
      simp only [hfun]

end Flapjack
