module

public import Flapjack.FiniteMap.BroadCodec
public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.UnionExact

@[expose] public section

/-!
# HOL `fevery_funion`

Counterpart of `fevery_funion`
(`HOL/src/finite_maps/finite_mapScript.sml`): a predicate that holds on every
defined entry of both maps holds on every defined entry of their union.  HOL's
`FEVERY` is rendered by `fevery`, whose body applies `holFapply` to each
domain key, so the `[Nonempty β]` instance is the total-`FAPPLY` rendering and
is recorded with `total_function_inhabitants`.
-/

namespace Flapjack.HolFiniteMapExact

/-- Canonical map codec roundtrip for the `fevery_funion` first map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_feveryFunion_m1 {α β : Type}
    (m1 : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m1)).lookup key = m1.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m1)).finiteSupport = m1.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m1) = m1 := by
  cases m1
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical map codec roundtrip for the `fevery_funion` second map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_feveryFunion_m2 {α β : Type}
    (m2 : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m2)).lookup key = m2.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m2)).finiteSupport = m2.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m2) = m2 := by
  cases m2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `fevery_funion`: the union keeps every defined entry's predicate
    property, since each union key is defined in at least one operand and the
    left-biased lookup returns that operand's value. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "fevery_funion"
  (fmap_as_finite_support_parameters := [m1, m2])
  (total_function_inhabitants := [β])]
theorem feveryFunion {α β : Type} [Nonempty β] (P : α × β → Prop)
    (m1 : HolFiniteMapExact α β) (m2 : HolFiniteMapExact α β)
    (h : fevery P m1 ∧ fevery P m2) :
    fevery P (m1.union m2) := by
  obtain ⟨h1, h2⟩ := h
  intro x hx
  have hx' : (m1.union m2).lookup x ≠ none := hx
  cases hl : m1.lookup x with
  | some value =>
    have hd : x ∈ m1.domain := by
      change m1.lookup x ≠ none
      rw [hl]
      simp
    have hfx : holFapply (m1.union m2) x = holFapply m1 x := by
      simp [holFapply, hl]
    rw [hfx]
    exact h1 x hd
  | none =>
    have hx2 : m2.lookup x ≠ none := by
      rw [HolFiniteMapExact.lookup_union, hl] at hx'
      exact hx'
    have hd : x ∈ m2.domain := by
      change m2.lookup x ≠ none
      exact hx2
    have hfx : holFapply (m1.union m2) x = holFapply m2 x := by
      simp [holFapply, hl]
    rw [hfx]
    exact h2 x hd

end Flapjack.HolFiniteMapExact
