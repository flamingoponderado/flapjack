import Flapjack.Misc.Sptree.Range
import Flapjack.Misc.Sptree.Wf
namespace Flapjack

private theorem sptEqShape_refl_test {α : Type} (t : Spt α) : sptEqShape t t = true := by
  induction t with
  | ln => rfl
  | ls _ => rfl
  | bn l r ihl ihr => simp [sptEqShape, ihl, ihr]
  | bs l _ r ihl ihr => simp [sptEqShape, ihl, ihr]

theorem sptEq_test {α : Type} (t1 t2 : Spt α) :
    t1 = t2 ↔ sptEqShape t1 t2 = true ∧
      (∀ k v, sptLookup k t1 = some v → sptLookup k t2 = some v) := by
  induction t1 generalizing t2 with
  | ln => cases t2 <;> simp [sptEqShape, sptLookup]
  | ls v => cases t2 <;> simp [sptEqShape, sptLookup, eq_comm]
  | bn l r ihl ihr =>
      cases t2 with
      | ln => simp [sptEqShape, sptLookup]
      | ls _ => simp [sptEqShape, sptLookup]
      | bs _ _ _ => simp [sptEqShape, sptLookup]
      | bn r1 r2 =>
        simp only [sptEqShape, Bool.and_eq_true, Spt.bn.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨sptEqShape_refl_test _, sptEqShape_refl_test _⟩, fun k v h => h⟩
        · rintro ⟨⟨hs1, hs2⟩, hlook⟩
          have hl : l = r1 := (ihl r1).mpr ⟨hs1, fun j v hv => by
            have := hlook (2 * j + 2) v
            rw [sptLookup_left_bn, sptLookup_left_bn] at this
            exact this hv⟩
          have hr : r = r2 := (ihr r2).mpr ⟨hs2, fun j v hv => by
            have := hlook (2 * j + 1) v
            rw [sptLookup_right_bn, sptLookup_right_bn] at this
            exact this hv⟩
          exact ⟨hl, hr⟩
  | bs l v r ihl ihr =>
      cases t2 with
      | ln => simp [sptEqShape, sptLookup]
      | ls _ => simp [sptEqShape, sptLookup]
      | bn _ _ => simp [sptEqShape, sptLookup]
      | bs r1 v2 r2 =>
        simp only [sptEqShape, Bool.and_eq_true, Spt.bs.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨⟨sptEqShape_refl_test _, sptEqShape_refl_test _⟩, fun k w h => h⟩
        · rintro ⟨⟨hs1, hs2⟩, hlook⟩
          have hv : v = v2 := by
            have h0 := hlook 0 v (by simp [sptLookup])
            simpa [sptLookup, eq_comm] using h0
          have hl : l = r1 := (ihl r1).mpr ⟨hs1, fun j w hw => by
            have := hlook (2 * j + 2) w
            rw [sptLookup_left_bs, sptLookup_left_bs] at this
            exact this hw⟩
          have hr : r = r2 := (ihr r2).mpr ⟨hs2, fun j w hw => by
            have := hlook (2 * j + 1) w
            rw [sptLookup_right_bs, sptLookup_right_bs] at this
            exact this hw⟩
          exact ⟨hl, hv, hr⟩

end Flapjack
