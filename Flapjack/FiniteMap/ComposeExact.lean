module

public import Flapjack.FiniteMap.RangeExact
public import Flapjack.FiniteMap.Exact

@[expose] public section

namespace Flapjack.HolFiniteMapExact

/-- Independent raw lookup for the `o_f` codec witness: compose the source
    lookup with `f`, keeping absence. -/
def composeFunRaw {α β γ : Type} (f : β → γ) (lookup : α → Option β) (key : α) :
    Option γ :=
  (lookup key).map f

/-- Exact HOL `o_f` (`HOL/src/finite_maps/finite_mapScript.sml`): HOL specifies
`FDOM (f o_f g) = FDOM g` and `(f o_f g)⟨x⟩ = f (g⟨x⟩)` on that domain. The
canonical carrier is the same lookup, with `g`'s support as its witness. This is
the function-composition operation, distinct from the map-map `compose`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "o_f_DEF"
  (fmap_as_finite_support_result)]
def composeFun (f : β → γ) (map : HolFiniteMapExact α β) : HolFiniteMapExact α γ where
  lookup key := composeFunRaw f map.lookup key
  finiteSupport := by
    obtain ⟨keys, hkeys⟩ := map.finiteSupport
    refine ⟨keys, ?_⟩
    intro key hlookup
    apply hkeys key
    unfold composeFunRaw at hlookup
    cases h : map.lookup key
    all_goals simp [h] at hlookup ⊢

/-- The canonical `o_f` agrees with the independent raw composition. -/
theorem holFmapAsFiniteSupportResultWitness_composeFun {α β γ : Type} (f : β → γ)
    (map : HolFiniteMapExact α β) (key : α) :
    (composeFun f map).lookup key = composeFunRaw f map.lookup key := rfl

end Flapjack.HolFiniteMapExact
