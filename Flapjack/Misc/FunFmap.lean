module

public import Flapjack.Misc.FiniteMapApply
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# HOL `FUN_FMAP` and `FUN_FMAP_FAPPLY_FEMPTY_FAPPLY`

HOL's `FUN_FMAP f s` is the finite map with domain `s` sending each `x ∈ s` to
`f x`.  `FUN_FMAP_FAPPLY_FEMPTY_FAPPLY` (`cakeml/misc/miscScript.sml:1711`)
records that the map built from the constant `FEMPTY ' _` function is itself
the everywhere-undefined map.
-/

namespace Flapjack

attribute [local instance] Classical.propDecidable

/-- HOL `FUN_FMAP` (`HOL/src/finite_maps/finite_mapScript.sml`): the finite map
    with domain `s` that sends each `x ∈ s` to `f x`.  HOL-stdlib
    infrastructure with no CakeML declaration of its own, so untagged.  The
    support witness comes from `s.Finite.exists_finset`, which needs no
    `DecidableEq`, so the rendering adds no instance beyond HOL's. -/

noncomputable def holFunFmap {α β : Type} (f : α → β) (s : Set α) (hs : s.Finite) :
    HolFiniteMapExact α β where
  lookup x := if x ∈ s then some (f x) else none
  finiteSupport := by
    obtain ⟨t, ht⟩ := hs.exists_finset
    refine ⟨t.toList, ?_⟩
    intro key hkey
    have hmem : key ∈ s := by
      by_contra h
      rw [ite_eq_right h] at hkey
      exact hkey rfl
    exact Finset.mem_toList.mpr ((ht key).mpr hmem)

/-- HOL `FUN_FMAP_FAPPLY_FEMPTY_FAPPLY` (`cakeml/misc/miscScript.sml:1711`):
    `FUN_FMAP ($FAPPLY FEMPTY) s ' x = FEMPTY ' x` for finite `s` — on `s`
    both sides are `FAPPLY FEMPTY x`, and off `s` both are the unspecified
    out-of-domain value.  The instance renders HOL's total `FAPPLY`. -/
@[hol "cakeml/misc/miscScript.sml" "FUN_FMAP_FAPPLY_FEMPTY_FAPPLY"
  (total_function_inhabitants := [β])]
theorem holFunFmapFapplyEmpty {α β : Type} [Nonempty β]
    (s : Set α) (hs : s.Finite) (x : α) :
    holFapply (holFunFmap (fun y => holFapply (HolFiniteMapExact.empty (α := α) (β := β)) y)
        s hs) x =
      holFapply (HolFiniteMapExact.empty (α := α) (β := β)) x := by
  classical
  by_cases hx : x ∈ s
  · simp only [holFapply, holFunFmap, hx, ite_true, HolFiniteMapExact.empty]
  · simp only [holFapply, holFunFmap, hx, ite_false, HolFiniteMapExact.empty]

end Flapjack
