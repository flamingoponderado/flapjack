module

public import Flapjack.Basis.Pure.Mlmap
public import Flapjack.FiniteMap.CardinalityExact
public import Flapjack.FiniteMap.Exact
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.FiniteMap.UnionExact
public import Flapjack.Misc.BalancedMap.InsertCorrect
public import Flapjack.Misc.BalancedMap.KeySets
public import Flapjack.Misc.BalancedMap.LookupSemantics
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Card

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
      · simp only [hq, ite_false, Flapjack.HolFiniteMapExact.updateEq,
          Flapjack.FUPDATE_HOL, Flapjack.HolFiniteMapExact.union]
        rw [ihl, ihr]
        rfl

open Flapjack.HolFiniteMapExact

/-- HOL-equality extensionality for the canonical carrier: two maps are equal
    iff their lookups agree (HOL `fmap_FLOOKUP_EQ`, a `[local]` helper of
    `mlmapScript.sml`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "fmap_FLOOKUP_EQ"
  (fmap_as_finite_support_relation := [f1, f2])]
theorem fmapLookupEq {α β : Type} (f1 : HolFiniteMapExact α β)
    (f2 : HolFiniteMapExact α β) :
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
  have hmem : a ∈ ({b} : Set α) := by
    have := congrArg (fun s : Set α => a ∈ s) h
    simpa using this
  simpa using hmem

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
    · rw [ite_eq_right (fun h => hxs (hf h)), ite_eq_right hxs]
  · have hj' : ∀ x, j ≠ f x := fun x h => hj ⟨x, h⟩
    rw [lookup_mapKeys_of_not_range _ hj']
    simp only [eraseEq, FDOMSUB_HOL]
    rw [ite_eq_right (hj' s), lookup_mapKeys_of_not_range _ hj']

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

/-- Exact port of HOL `lookup_insert` (`mlmapScript.sml:141-147`): under
    `map_ok`, inserting `(k1,v)` makes `k1` map to `v` and leaves every other
    key's lookup unchanged.  `DecidableEq α` renders HOL's total `=` in the
    key test. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "lookup_insert"]
theorem lookup_insert {α β : Type} [DecidableEq α] (m : Mlmap α β) (k1 : α) (v : β)
    (k2 : α) (h : mapOk m) :
    Mlmap.lookup (Mlmap.insert m k1 v) k2 =
      if k1 = k2 then some v else Mlmap.lookup m k2 := by
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h
  have hgood : Flapjack.FiniteMap.Comparison.goodCmp cmp :=
    Flapjack.FiniteMap.Comparison.totOrderImpGoodCmp cmp htot
  have hins := insertThm cmp k1 v tree ⟨hgood, hinv⟩
  have hnew := lookupThm cmp k2 (Flapjack.Misc.BalancedMap.insert cmp k1 v tree)
    ⟨hgood, hins.1⟩
  have hold := lookupThm cmp k2 tree ⟨hgood, hinv⟩
  simp only [Flapjack.Basis.Pure.Mlmap.lookup, Flapjack.Basis.Pure.Mlmap.insert, hnew,
    hins.2, hold, Flapjack.HolFiniteMapExact.updateEq, Flapjack.FUPDATE_HOL]
  have hkey : keySet cmp k2 = keySet cmp k1 ↔ k1 = k2 := by
    rw [keySetEq cmp k2 k1 hgood]
    exact ⟨fun he => ((htot.1 k2 k1).mp he).symm, fun he => (htot.1 k2 k1).mpr he.symm⟩
  by_cases h12 : k1 = k2
  · rw [ite_eq_left h12, ite_eq_left (hkey.mpr h12)]
  · rw [ite_eq_right h12, ite_eq_right (fun he => h12 (hkey.mp he))]

/-- Exact port of HOL `TotOrd_key_set` (`mlmapScript.sml:205-208`): under a
    total order, the comparator-equivalence class of a key is its singleton. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "TotOrd_key_set"]
theorem totOrd_keySet {α : Type} (cmp : α → α → Ordering) (k : α)
    (h : Flapjack.FiniteMap.Toto.totOrd cmp) :
    keySet cmp k = ({k} : Set α) := by
  ext query
  show cmp k query = .eq ↔ query = k
  rw [h.1 k query]
  exact eq_comm

/-- `MAP_KEYS` of the constant empty map is the empty map. -/
theorem mapKeysSingleton_empty {α β : Type} :
    mapKeys (fun x => ({x} : Set α)) (HolFiniteMapExact.empty : HolFiniteMapExact α β) =
      HolFiniteMapExact.empty := by
  apply ext_lookup
  intro j
  by_cases hj : ∃ x, j = (fun y => ({y} : Set α)) x
  · obtain ⟨x, rfl⟩ := hj
    rw [lookup_mapKeys_of_injective singletonSet_injective]
    rfl
  · rw [lookup_mapKeys_of_not_range _ (fun x h => hj ⟨x, h⟩)]
    rfl

/-- Exact port of HOL `empty_thm` (`mlmapScript.sml:243-248`): the empty mlmap
    is well formed exactly under a total order, and its finite map is
    `FEMPTY`. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "empty_thm"
  (fmap_as_finite_support_empty)]
theorem empty_thm {α β γ : Type} [DecidableEq α] (cmp : α → α → Ordering) :
    (mapOk (Flapjack.Basis.Pure.Mlmap.empty (α := α) (β := β) cmp) ↔
        Flapjack.FiniteMap.Toto.totOrd cmp) ∧
      toFmap (Flapjack.Basis.Pure.Mlmap.empty (α := α) (β := γ) cmp) =
        (HolFiniteMapExact.empty : HolFiniteMapExact α γ) := by
  constructor
  · simp [mapOk, Flapjack.Basis.Pure.Mlmap.empty, Flapjack.Misc.BalancedMap.empty,
      Flapjack.Misc.BalancedMap.invariant]
  · rfl

theorem holFmapAsFiniteSupportEmptyWitness_empty_thm {α β : Type} (query : α) :
    (HolFiniteMapExact.empty : HolFiniteMapExact α β).lookup query = none := rfl

/-- `MAP_KEYS` preserves the cardinality of the defined domain under an
    injective rename (Flapjack carrier infrastructure for HOL `FCARD`). -/
theorem card_mapKeys_of_injective {α β γ : Type} {f : α → γ} (hf : Function.Injective f)
    (m : HolFiniteMapExact α β) : (mapKeys f m).card = m.card := by
  classical
  have hdom : (mapKeys f m).domain = f '' m.domain := by
    ext k
    simp only [domain, Set.mem_image]
    constructor
    · intro hk
      obtain ⟨x, hx, rfl⟩ := ((mapKeys_spec f m).1 k).mp hk
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((mapKeys_spec f m).1 (f x)).mpr ⟨x, hx, rfl⟩
  have h1 : (mapKeys f m).card = (mapKeys f m).domain.ncard := by
    rw [card, ← Set.ncard_eq_toFinset_card _ (mapKeys f m).domain_finite]
  have h2 : m.card = m.domain.ncard := by
    rw [card, ← Set.ncard_eq_toFinset_card _ m.domain_finite]
  rw [h1, h2, hdom, Set.ncard_image_of_injective _ hf]

end Flapjack.Basis.Pure.MlmapFmap
