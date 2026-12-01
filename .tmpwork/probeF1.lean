import Flapjack.FiniteMap.UnionExact
import Flapjack.FiniteMap.Exact
open Classical
namespace Flapjack.HolFiniteMapExact

theorem funionFupdate2 [DecidableEq α] (f g : HolFiniteMapExact α β) (x : α) (y : β) :
    f.union (g.updateEq (x, y)) =
      if x ∈ f.domain then f.union g else (f.union g).updateEq (x, y) := by
  by_cases hx : x ∈ f.domain
  · rw [if_pos hx]
    have hpoint : ∀ k, (f.union (g.updateEq (x, y))).lookup k = (f.union g).lookup k := by
      intro k
      by_cases hk : k = x
      · rw [hk]
        have hfx : f.lookup x ≠ none := hx
        simp only [lookup_union, lookup_updateEq, FUPDATE_HOL]
        cases hfl : f.lookup x
        · exact absurd hfl hfx
        · simp
      · simp [lookup_union, lookup_updateEq, FUPDATE_HOL, hk]
    cases h1 : f.union (g.updateEq (x, y)) with
    | mk l1 s1 =>
      cases h2 : f.union g with
      | mk l2 s2 =>
        simp only [h1, h2] at hpoint
        rw [HolFiniteMapExact.mk.injEq]
        exact funext hpoint
  · rw [if_neg hx]
    have hfx : f.lookup x = none := by
      cases hfl : f.lookup x with
      | none => rfl
      | some v =>
        have hne : f.lookup x ≠ none := by
          rw [hfl]
          simp
        exact absurd hne hx
    have hpoint : ∀ k, (f.union (g.updateEq (x, y))).lookup k =
        ((f.union g).updateEq (x, y)).lookup k := by
      intro k
      by_cases hk : k = x
      · rw [hk]
        simp [lookup_union, lookup_updateEq, FUPDATE_HOL, hfx]
      · simp [lookup_union, lookup_updateEq, FUPDATE_HOL, hk]
    cases h1 : f.union (g.updateEq (x, y)) with
    | mk l1 s1 =>
      cases h2 : (f.union g).updateEq (x, y) with
      | mk l2 s2 =>
        simp only [h1, h2] at hpoint
        rw [HolFiniteMapExact.mk.injEq]
        exact funext hpoint

end Flapjack.HolFiniteMapExact
