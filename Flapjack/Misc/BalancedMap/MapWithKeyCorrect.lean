module

public import Flapjack.Misc.BalancedMap.UnionWithKeyCorrect
public import Flapjack.Misc.BalancedMap.Choice
public import Flapjack.FiniteMap.Exact
public import Flapjack.FiniteMap.ComposeExact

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

private theorem composeFun_union {α β γ : Type} (f : β → γ)
    (m1 m2 : HolFiniteMapExact α β) :
    composeFun f (m1.union m2) =
      (composeFun f m1).union (composeFun f m2) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  simp only [composeFun, composeFunRaw, HolFiniteMapExact.lookup_union]
  cases h1 : m1.lookup q with
  | none =>
    cases h2 : m2.lookup q with
    | none => simp
    | some v => simp
  | some v => simp

private theorem composeFun_updateEq {α β γ : Type} [DecidableEq α]
    (f : β → γ) (m : HolFiniteMapExact α β) (k : α) (v : β) :
    composeFun f (m.updateEq (k, v)) =
      (composeFun f m).updateEq (k, f v) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  simp only [composeFun, composeFunRaw, HolFiniteMapExact.lookup_updateEq,
    FUPDATE_HOL]
  by_cases h : q = k
  · simp [h]
  · simp [h]

/-- HOL `map_thm`: mapping values preserves the invariant and sends the
semantic finite map through HOL's `o_f` composition.
Length note: HOL is 12 lines (3600-3611), Lean is 60 lines plus 24 lines of
new composition helpers (84 total, about 7x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "map_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap, Flapjack.HolFiniteMapExact.composeFun])]
theorem mapThm {κ ν ρ : Type} (t : Map κ ν)
    (cmp : κ → κ → Ordering) (f : ν → ρ)
    (h : goodCmp cmp ∧ invariant cmp t) :
    invariant cmp (map f t) ∧
      toFmap cmp (map f t) = composeFun f (toFmap cmp t) := by
  revert h
  induction t with
  | tip =>
    intro _
    constructor
    · trivial
    · apply HolFiniteMapExact.ext_lookup
      intro q
      simp [map, mapWithKey, toFmap, composeFun, composeFunRaw,
        HolFiniteMapExact.lookup_empty]
  | bin s kx x l r ihl ihr =>
    intro h
    rcases h with ⟨hgood, hinv⟩
    rcases hinv with ⟨hs, hlo, hro, hbal, hil, hir⟩
    have hL := ihl ⟨hgood, hil⟩
    have hR := ihr ⟨hgood, hir⟩
    have hsizeL : structureSize (map f l) = structureSize l :=
      structureSize_mapWithKey (fun (_ : κ) (x : ν) => f x) l
    have hsizeR : structureSize (map f r) = structureSize r :=
      structureSize_mapWithKey (fun (_ : κ) (x : ν) => f x) r
    have hsizeL' : size (map f l) = size l := by
      rw [structureSizeThm cmp (map f l) hL.1, hsizeL]
      exact (structureSizeThm cmp l hil).symm
    have hsizeR' : size (map f r) = size r := by
      rw [structureSizeThm cmp (map f r) hR.1, hsizeR]
      exact (structureSizeThm cmp r hir).symm
    have hmapL := hL.2
    have hmapR := hR.2
    change invariant cmp (.bin s kx (f x) (map f l) (map f r)) ∧
      toFmap cmp (.bin s kx (f x) (map f l) (map f r)) =
        composeFun f (toFmap cmp (.bin s kx x l r))
    constructor
    · refine ⟨?_, ?_, ?_, ?_, hL.1, hR.1⟩
      · rw [hsizeL, hsizeR]
        exact hs
      · exact (keyOrdered_mapWithKey cmp (fun (_ : κ) (x : ν) => f x)
          kx .gt l).mpr hlo
      · exact (keyOrdered_mapWithKey cmp (fun (_ : κ) (x : ν) => f x)
          kx .lt r).mpr hro
      · rw [hsizeL', hsizeR']
        exact hbal
    · apply HolFiniteMapExact.ext_lookup
      intro q
      rw [show toFmap cmp (.bin s kx (f x) (map f l) (map f r)) =
          (((toFmap cmp (map f l)).union (toFmap cmp (map f r))).updateEq
            (keySet cmp kx, f x)) by simp [toFmap],
        show toFmap cmp (.bin s kx x l r) =
          (((toFmap cmp l).union (toFmap cmp r)).updateEq
            (keySet cmp kx, x)) by simp [toFmap]]
      rw [hmapL, hmapR]
      symm
      rw [composeFun_updateEq, composeFun_union]

end Flapjack.Misc.BalancedMap
