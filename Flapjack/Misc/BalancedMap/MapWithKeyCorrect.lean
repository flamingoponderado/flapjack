module

public import Flapjack.Misc.BalancedMap.UnionWithKeyCorrect
public import Flapjack.Misc.BalancedMap.Choice
public import Flapjack.FiniteMap.Exact

@[expose] public section

/-!
# Balanced-map `mapWithKey` correctness with HOL's `CHOICE`

Untagged port of `mapWithKey_thm` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml`.
HOL's `FMAP_MAP2` is rendered by `HolFiniteMapExact.map2` and `CHOICE` by
`holChoice` (`Classical.epsilon`).  Because the `CHOICE` rendering has no
approved qualifier, the theorem remains untagged; its statement otherwise
matches HOL (the unused `y` binder in HOL's response premise is vacuous and
omitted).
-/

namespace Flapjack.Misc.BalancedMap

open FiniteMap.Comparison
open Flapjack.HolFiniteMapExact

private theorem keyOrdered_mapWithKey {κ ν ρ : Type}
    (cmp : κ → κ → Ordering) (f : κ → ν → ρ) (key : κ) (result : Ordering)
    (t : Map κ ν) :
    keyOrdered cmp key (mapWithKey f t) result ↔ keyOrdered cmp key t result := by
  induction t with
  | tip => rfl
  | bin s kx x l r ihl ihr =>
      simp [mapWithKey, keyOrdered, ihl, ihr]

private theorem structureSize_mapWithKey {κ ν ρ : Type}
    (f : κ → ν → ρ) (t : Map κ ν) :
    structureSize (mapWithKey f t) = structureSize t := by
  induction t with
  | tip => rfl
  | bin s kx x l r ihl ihr =>
      simp [mapWithKey, structureSize, ihl, ihr]

private theorem holChoice_map_key {κ ν ρ : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (f : κ → ν → ρ)
    (hresp : ∀ k1 k2 x, cmp k1 k2 = .eq → f k1 x = f k2 x)
    (k1 k2 : κ) (hkey : keySet cmp k1 = keySet cmp k2) (x : ν) :
    f (holChoice (keySet cmp k1)) x = f k2 x := by
  have hmem : holChoice (keySet cmp k1) ∈ keySet cmp k1 :=
    holChoice_mem (keySet cmp k1) ⟨k1, (keySetEquiv cmp hgood).1 k1⟩
  have hmem2 : holChoice (keySet cmp k1) ∈ keySet cmp k2 := by
    rw [← hkey]
    exact hmem
  exact hresp (holChoice (keySet cmp k1)) k2 x (hgood.2.1 k2 _ hmem2)

/-- HOL `mapWithKey_thm` with `FMAP_MAP2` rendered by `map2` and `CHOICE`
    rendered by `holChoice` (`Classical.epsilon`).  UNTAGGED because no
    approved qualifier records that rendering; the statement otherwise matches
    HOL, omitting HOL's vacuous unused `y` binder.  Length note: HOL is 36
    lines (3563-3598); Lean is 82 lines plus shared helpers (about 111 lines
    total, about 3.1x, disclosed over 2x). -/
theorem mapWithKeyThm {κ ν ρ : Type} [Nonempty κ]
    (t : Map κ ν) (cmp : κ → κ → Ordering) (f : κ → ν → ρ)
    (premise : goodCmp cmp ∧ invariant cmp t ∧
      (∀ k1 k2 x, cmp k1 k2 = .eq → f k1 x = f k2 x)) :
    invariant cmp (mapWithKey f t) ∧
      toFmap cmp (mapWithKey f t) =
        (toFmap cmp t).map2
          (fun p : Set κ × ν => f (holChoice p.1) p.2) := by
  classical
  revert premise
  induction t with
  | tip =>
      intro premise
      constructor
      · trivial
      · apply HolFiniteMapExact.ext_lookup
        intro q
        rw [mapWithKey, toFmap, toFmap, HolFiniteMapExact.lookup_map2]
        simp [HolFiniteMapExact.lookup_empty]
  | bin s kx x l r ihl ihr =>
      intro premise
      rcases premise with ⟨hgood, hinv, hresp⟩
      rcases hinv with ⟨hs, hlo, hro, hbal, hil, hir⟩
      have hL := ihl ⟨hgood, hil, hresp⟩
      have hR := ihr ⟨hgood, hir, hresp⟩
      have hfoL : keyOrdered cmp kx (mapWithKey f l) .gt :=
        (keyOrdered_mapWithKey cmp f kx .gt l).mpr hlo
      have hfoR : keyOrdered cmp kx (mapWithKey f r) .lt :=
        (keyOrdered_mapWithKey cmp f kx .lt r).mpr hro
      constructor
      · have hsizeL : size (mapWithKey f l) = size l := by
          rw [structureSizeThm cmp (mapWithKey f l) hL.1,
            structureSize_mapWithKey f l]
          exact (structureSizeThm cmp l hil).symm
        have hsizeR : size (mapWithKey f r) = size r := by
          rw [structureSizeThm cmp (mapWithKey f r) hR.1,
            structureSize_mapWithKey f r]
          exact (structureSizeThm cmp r hir).symm
        refine ⟨?_, hfoL, hfoR, ?_, hL.1, hR.1⟩
        · rw [structureSize_mapWithKey f l, structureSize_mapWithKey f r]
          exact hs
        · rw [hsizeL, hsizeR]
          exact hbal
      · have hmapL := hL.2
        have hmapR := hR.2
        apply HolFiniteMapExact.ext_lookup
        intro q
        have hLHS : toFmap cmp (mapWithKey f (.bin s kx x l r)) =
            (((toFmap cmp l).map2
                (fun p : Set κ × ν => f (holChoice p.1) p.2)).union
              ((toFmap cmp r).map2
                (fun p : Set κ × ν => f (holChoice p.1) p.2))).updateEq
              (keySet cmp kx, f kx x) := by
          simp only [mapWithKey, toFmap]
          rw [hmapL, hmapR]
        rw [hLHS]
        rw [HolFiniteMapExact.lookup_map2]
        by_cases hq : q = keySet cmp kx
        · subst hq
          have hfx := holChoice_map_key cmp hgood f hresp kx kx rfl x
          have hTlook : (toFmap cmp (.bin s kx x l r)).lookup
              (keySet cmp kx) = some x := by
            simp [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
          rw [hTlook, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
            ite_eq_left rfl]
          simp [hfx]
        · have hTlook : (toFmap cmp (.bin s kx x l r)).lookup q =
              ((toFmap cmp l).union (toFmap cmp r)).lookup q := by
            simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
              hq, ite_false]
          rw [hTlook, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
            ite_eq_right hq]
          simp only [HolFiniteMapExact.lookup_map2,
            HolFiniteMapExact.lookup_union]
          cases hl : (toFmap cmp l).lookup q with
          | some v =>
              simp
          | none =>
              cases hr : (toFmap cmp r).lookup q with
              | some v => simp
              | none => simp

end Flapjack.Misc.BalancedMap
