module

public import Flapjack.Basis.Pure.Mlmap
public import Flapjack.FiniteMap.Exact
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.FiniteMap.UnionExact
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
The finite-map view of CakeML's `mlmap`: HOL `to_fmap_def`
(`cakeml/basis/pure/mlmapScript.sml:129-134`).

This lives in its own module because the finite-map carrier modules pull in
Mathlib's `dupNamespace` linter (enabled by default in
`Mathlib.Tactic.Linter.Lint`), which would flag the pre-existing
`Flapjack.Basis.Pure.Mlmap.Mlmap` inductive in `Mlmap.lean`; keeping the
carrier imports out of `Mlmap.lean` keeps that module warning-free.
-/

namespace Flapjack.Basis.Pure.MlmapFmap

open Flapjack.Basis.Pure.Mlmap Flapjack.Misc.BalancedMap

/-- Recursive finite-map view of a balanced-map tree, keyed by the raw key:
    HOL's `to_fmap` unions the two subtrees and then updates with the root
    binding. -/
noncomputable def toFmapAux {α β : Type} [DecidableEq α] (cmp : α → α → Ordering) :
    Map α β → HolFiniteMapExact α β
  | .tip => HolFiniteMapExact.empty
  | .bin _ k v l r =>
      ((toFmapAux cmp l).union (toFmapAux cmp r)).updateEq (k, v)

/-- Exact port of HOL `to_fmap_def` (`mlmapScript.sml:129-134`):
`to_fmap (Map cmp Tip) = FEMPTY` and
`to_fmap (Map cmp (Bin s k v l r)) =
 (to_fmap (Map cmp l) ⊌ to_fmap (Map cmp r)) |+ (k,v)`.

The finite-support carrier `HolFiniteMapExact` is the reviewed canonical
rendering of HOL's `'a |-> 'b`; `DecidableEq α` renders HOL's total `=`.
`holFmapAsFiniteSupportResultWitness_toFmap` states the lookup-level
correspondence with an independent raw left-biased lookup. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "to_fmap_def"
  (fmap_as_finite_support_result)]
noncomputable def toFmap {α β : Type} [DecidableEq α] :
    Mlmap α β → HolFiniteMapExact α β
  | .mk cmp tree => toFmapAux cmp tree

/-- Independent raw left-biased lookup for `to_fmap`: the root binding wins,
    otherwise the left subtree before the right, matching
    `(funion l r) |+ (k,v)` at every query. -/
def toFmapRawLookup {α β : Type} [DecidableEq α] (cmp : α → α → Ordering) :
    Map α β → α → Option β
  | .tip, _ => none
  | .bin _ k v l r, query =>
      if query = k then some v
      else match toFmapRawLookup cmp l query with
        | none => toFmapRawLookup cmp r query
        | some found => some found

/-- The canonical `toFmap` agrees, query by query, with the raw lookup. -/
theorem holFmapAsFiniteSupportResultWitness_toFmap {α β : Type} [DecidableEq α]
    (cmp : α → α → Ordering) (tree : Map α β) (query : α) :
    (toFmap (.mk cmp tree)).lookup query = toFmapRawLookup cmp tree query := by
  induction tree with
  | tip => rfl
  | bin n k v l r ihl ihr =>
      simp only [toFmap, toFmapAux, toFmapRawLookup] at ihl ihr ⊢
      by_cases hq : query = k
      · simp [hq, Flapjack.HolFiniteMapExact.updateEq, Flapjack.FUPDATE_HOL]
      · simp only [hq, if_false, Flapjack.HolFiniteMapExact.updateEq,
          Flapjack.FUPDATE_HOL, Flapjack.HolFiniteMapExact.union]
        rw [ihl, ihr]
        rfl

open Flapjack.HolFiniteMapExact

/-- HOL-equality extensionality for the canonical carrier: two maps are equal
    iff their lookups agree (HOL `fmap_FLOOKUP_EQ`, a `[local]` helper of
    `mlmapScript.sml`). -/
theorem fmapLookupEq {α β : Type} (f1 f2 : HolFiniteMapExact α β) :
    f1 = f2 ↔ f1.lookup = f2.lookup := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply ext_lookup
    intro k
    rw [h]

/-- The singleton-set rename `x ↦ {x}` is injective. -/
theorem singletonSet_injective {α : Type} :
    Function.Injective (fun x : α => ({x} : Set α)) := by
  intro a b h
  have hfun : (fun x : α => x = a) = (fun x : α => x = b) := h
  have := congrFun hfun a
  simpa using this

/-- `MAP_KEYS` commutes with domain subtraction under an injective rename
    (Flapjack infrastructure for `MAP_KEYS_sing_set_DOMSUB`). -/
theorem mapKeysEraseEq_of_injective {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    {f : α → γ} (hf : Function.Injective f) (m : HolFiniteMapExact α β) (s : α) :
    (mapKeys f m).eraseEq (f s) = mapKeys f (m.eraseEq s) := by
  apply ext_lookup
  intro j
  by_cases hj : ∃ x, j = f x
  · obtain ⟨x, rfl⟩ := hj
    rw [lookup_mapKeys_of_injective hf (m.eraseEq s) x]
    simp only [eraseEq, FDOMSUB_HOL]
    rw [lookup_mapKeys_of_injective hf]
    by_cases hxs : x = s
    · subst hxs
      simp
    · rw [if_neg (fun h => hxs (hf h)), if_neg hxs]
  · have hj' : ∀ x, j ≠ f x := fun x h => hj ⟨x, h⟩
    rw [lookup_mapKeys_of_not_range _ hj']
    simp only [eraseEq, FDOMSUB_HOL]
    rw [if_neg (hj' s), lookup_mapKeys_of_not_range _ hj']

/-- `MAP_KEYS` commutes with left-biased union under an injective rename
    (Flapjack infrastructure for `MAP_KEYS_sing_set_FUNION`). -/
theorem mapKeysUnion_of_injective {α β γ : Type} {f : α → γ} (hf : Function.Injective f)
    (m1 m2 : HolFiniteMapExact α β) :
    mapKeys f (m1.union m2) = (mapKeys f m1).union (mapKeys f m2) := by
  apply ext_lookup
  intro j
  by_cases hj : ∃ x, j = f x
  · obtain ⟨x, rfl⟩ := hj
    simp only [Flapjack.HolFiniteMapExact.union, lookup_mapKeys_of_injective hf]
  · have hj' : ∀ x, j ≠ f x := fun x h => hj ⟨x, h⟩
    rw [lookup_mapKeys_of_not_range _ hj']
    simp only [Flapjack.HolFiniteMapExact.union, lookup_mapKeys_of_not_range _ hj']

/-- HOL `MAP_KEYS_sing_set` (`mlmapScript.sml:246`): renaming by the
    singleton-set map is injective on the canonical carrier. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "MAP_KEYS_sing_set"
  (fmap_as_finite_support_relation := [f1, f2])]
theorem mapKeysSingletonInj {α β : Type} (f1 : HolFiniteMapExact α β)
    (f2 : HolFiniteMapExact α β) :
    mapKeys (fun x => ({x} : Set α)) f1 = mapKeys (fun x => ({x} : Set α)) f2 ↔
      f1 = f2 := by
  constructor
  · intro h
    apply ext_lookup
    intro x
    rw [← lookup_mapKeys_of_injective singletonSet_injective f1 x,
      ← lookup_mapKeys_of_injective singletonSet_injective f2 x, h]
  · intro h
    rw [h]

/-- HOL `MAP_KEYS_sing_set_UPDATE` (`mlmapScript.sml:270`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "MAP_KEYS_sing_set_UPDATE"
  (fmap_as_finite_support_equality)]
theorem mapKeysSingletonUpdate {α β : Type} [DecidableEq α] (f : HolFiniteMapExact α β)
    (k : α) (v : β) :
    (mapKeys (fun x => ({x} : Set α)) f).updateEq ({k}, v) =
      mapKeys (fun x => ({x} : Set α)) (f.updateEq (k, v)) :=
  (mapKeys_updateEq singletonSet_injective f k v).symm

theorem holFmapAsFiniteSupportEqualityWitness_mapKeysSingletonUpdate {α β : Type}
    [DecidableEq α] (f : HolFiniteMapExact α β) (k : α) (v : β) (query : Set α) :
    ((mapKeys (fun x => ({x} : Set α)) f).updateEq ({k}, v)).lookup query =
      (mapKeys (fun x => ({x} : Set α)) (f.updateEq (k, v))).lookup query := by
  rw [mapKeysSingletonUpdate]

/-- HOL `MAP_KEYS_sing_set_DOMSUB` (`mlmapScript.sml:293`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "MAP_KEYS_sing_set_DOMSUB"
  (fmap_as_finite_support_equality)]
theorem mapKeysSingletonErase {α β : Type} [DecidableEq α] (f : HolFiniteMapExact α β)
    (k : α) :
    (mapKeys (fun x => ({x} : Set α)) f).eraseEq ({k}) =
      mapKeys (fun x => ({x} : Set α)) (f.eraseEq k) :=
  mapKeysEraseEq_of_injective singletonSet_injective f k

theorem holFmapAsFiniteSupportEqualityWitness_mapKeysSingletonErase {α β : Type}
    [DecidableEq α] (f : HolFiniteMapExact α β) (k : α) (query : Set α) :
    ((mapKeys (fun x => ({x} : Set α)) f).eraseEq ({k})).lookup query =
      (mapKeys (fun x => ({x} : Set α)) (f.eraseEq k)).lookup query := by
  rw [mapKeysSingletonErase]

/-- HOL `MAP_KEYS_sing_set_FUNION` (`mlmapScript.sml:314`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "MAP_KEYS_sing_set_FUNION"
  (fmap_as_finite_support_equality)]
theorem mapKeysSingletonUnion {α β : Type} (f1 f2 : HolFiniteMapExact α β) :
    (mapKeys (fun x => ({x} : Set α)) f1).union
        (mapKeys (fun x => ({x} : Set α)) f2) =
      mapKeys (fun x => ({x} : Set α)) (f1.union f2) :=
  (mapKeysUnion_of_injective singletonSet_injective f1 f2).symm

theorem holFmapAsFiniteSupportEqualityWitness_mapKeysSingletonUnion {α β : Type}
    (f1 f2 : HolFiniteMapExact α β) (query : Set α) :
    ((mapKeys (fun x => ({x} : Set α)) f1).union
        (mapKeys (fun x => ({x} : Set α)) f2)).lookup query =
      (mapKeys (fun x => ({x} : Set α)) (f1.union f2)).lookup query := by
  rw [mapKeysSingletonUnion]

end Flapjack.Basis.Pure.MlmapFmap
