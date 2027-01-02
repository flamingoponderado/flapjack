module

public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.FiniteMap.FunionFupdateExact
public import Flapjack.Misc.FiniteMapApply

@[expose] public section

/-!
# `FMERGE_WITH_KEY` on the canonical finite-support carrier

Counterparts of `FMERGE_WITH_KEY_DEF`, `FLOOKUP_FMERGE_WITH_KEY`,
`FMERGE_WITH_KEY_FEMPTY` and `FMERGE_WITH_KEY_FUPDATE` from
`HOL/src/finite_maps/finite_mapScript.sml`.
-/

namespace Flapjack.HolFiniteMapExact

/-- Independent raw lookup codec for `FMERGE_WITH_KEY`, used by the
canonical result witness. -/
def fmergeWithKeyRaw {α β : Type} (f : α → β → β → β)
    (lookup1 lookup2 : α → Option β) (key : α) : Option β :=
  match lookup1 key, lookup2 key with
  | some v1, some v2 => some (f key v1 v2)
  | some v1, none => some v1
  | none, some v2 => some v2
  | none, none => none

/-- HOL `FMERGE_WITH_KEY_DEF`: merge two maps, combining equal-key values
through `f`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FMERGE_WITH_KEY_DEF"
  (fmap_as_finite_support_result)]
def fmergeWithKey {α β : Type} (f : α → β → β → β)
    (m1 m2 : HolFiniteMapExact α β) : HolFiniteMapExact α β where
  lookup key := fmergeWithKeyRaw f m1.lookup m2.lookup key
  finiteSupport := by
    obtain ⟨keys1, h1⟩ := m1.finiteSupport
    obtain ⟨keys2, h2⟩ := m2.finiteSupport
    refine ⟨keys1 ++ keys2, ?_⟩
    intro key hlookup
    cases hk1 : m1.lookup key with
    | some v1 =>
        apply List.mem_append.mpr
        left
        exact h1 key (by simp [hk1])
    | none =>
        apply List.mem_append.mpr
        right
        apply h2 key
        intro hnone
        simp [fmergeWithKeyRaw, hk1, hnone] at hlookup

/-- Unconditional lookup witness for the canonical `FMERGE_WITH_KEY`. -/
theorem holFmapAsFiniteSupportResultWitness_fmergeWithKey {α β : Type}
    (f : α → β → β → β) (m1 m2 : HolFiniteMapExact α β) (key : α) :
    (fmergeWithKey f m1 m2).lookup key =
      fmergeWithKeyRaw f m1.lookup m2.lookup key := rfl

/-- Canonical-map witness for the first `FMERGE_WITH_KEY_DEF` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmergeWithKey_spec_m1
    {α β : Type} (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second `FMERGE_WITH_KEY_DEF` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmergeWithKey_spec_m2
    {α β : Type} (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

open Classical in
/-- Specification returned by HOL's `FMERGE_WITH_KEY_DEF`.
Length note: HOL is 24 lines (1150-1173). Lean is 107 lines including the
two parameter witnesses (about 4.5x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FMERGE_WITH_KEY_DEF"
  (fmap_as_finite_support_parameters := [m1, m2])
  (total_function_inhabitants := [β])]
theorem fmergeWithKey_spec {α β : Type} [Nonempty β]
    (f : α → β → β → β) (m1 : HolFiniteMapExact α β)
    (m2 : HolFiniteMapExact α β) :
    (fmergeWithKey f m1 m2).domain = m1.domain ∪ m2.domain ∧
      ∀ x, holFapply (fmergeWithKey f m1 m2) x =
        if x ∈ m1.domain ∧ x ∈ m2.domain then
          f x (holFapply m1 x) (holFapply m2 x)
        else if x ∈ m1.domain then holFapply m1 x else holFapply m2 x := by
  constructor
  · ext x
    change (fmergeWithKey f m1 m2).lookup x ≠ none ↔
      m1.lookup x ≠ none ∨ m2.lookup x ≠ none
    simp only [fmergeWithKey, fmergeWithKeyRaw]
    cases h1 : m1.lookup x with
    | some v1 =>
        cases h2 : m2.lookup x with
        | some v2 => simp
        | none => simp
    | none =>
        cases h2 : m2.lookup x with
        | some v2 => simp
        | none => simp
  · intro x
    by_cases h1 : x ∈ m1.domain
    · have h1ne : m1.lookup x ≠ none := by
        change x ∈ m1.domain
        exact h1
      cases hm1 : m1.lookup x with
      | none => exact absurd hm1 h1ne
      | some v1 =>
          by_cases h2 : x ∈ m2.domain
          · have h2ne : m2.lookup x ≠ none := by
              change x ∈ m2.domain
              exact h2
            cases hm2 : m2.lookup x with
            | none => exact absurd hm2 h2ne
            | some v2 =>
                have hL : (fmergeWithKey f m1 m2).lookup x =
                    some (f x v1 v2) := by
                  simp [fmergeWithKey, fmergeWithKeyRaw, hm1, hm2]
                rw [ite_eq_left ⟨h1, h2⟩, holFapply_of_lookup hL,
                  holFapply_of_lookup hm1, holFapply_of_lookup hm2]
          · have hm2 : m2.lookup x = none := by
              cases h : m2.lookup x with
              | none => rfl
              | some v =>
                  exfalso
                  apply h2
                  change m2.lookup x ≠ none
                  rw [h]
                  simp
            have hL : (fmergeWithKey f m1 m2).lookup x = some v1 := by
              simp [fmergeWithKey, fmergeWithKeyRaw, hm1, hm2]
            rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1,
              holFapply_of_lookup hL, holFapply_of_lookup hm1]
    · have hm1 : m1.lookup x = none := by
        cases h : m1.lookup x with
        | none => rfl
        | some v =>
            exfalso
            apply h1
            change m1.lookup x ≠ none
            rw [h]
            simp
      by_cases h2 : x ∈ m2.domain
      · have h2ne : m2.lookup x ≠ none := by
          change x ∈ m2.domain
          exact h2
        cases hm2 : m2.lookup x with
        | none => exact absurd hm2 h2ne
        | some v2 =>
            have hL : (fmergeWithKey f m1 m2).lookup x = some v2 := by
              simp [fmergeWithKey, fmergeWithKeyRaw, hm1, hm2]
            rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1,
              holFapply_of_lookup hL, holFapply_of_lookup hm2]
      · have hm2 : m2.lookup x = none := by
          cases h : m2.lookup x with
          | none => rfl
          | some v =>
              exfalso
              apply h2
              change m2.lookup x ≠ none
              rw [h]
              simp
        rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]
        simp [holFapply, fmergeWithKey, fmergeWithKeyRaw, hm1, hm2]

/-- Canonical-map witness for the first `FLOOKUP_FMERGE_WITH_KEY` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_flookupFmergeWithKey_m1
    {α β : Type} (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second `FLOOKUP_FMERGE_WITH_KEY` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_flookupFmergeWithKey_m2
    {α β : Type} (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

/-- HOL `FLOOKUP_FMERGE_WITH_KEY`: lookup of a key merge follows the two
underlying lookups and combines both present values with `f`.
Length note: HOL is 11 lines (1175-1185). Lean is 38 lines including the two
parameter witnesses (about 3.5x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FLOOKUP_FMERGE_WITH_KEY" 1184
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem flookupFmergeWithKey {α β : Type} (f : α → β → β → β)
    (m1 : HolFiniteMapExact α β) (m2 : HolFiniteMapExact α β) (k : α) :
    (fmergeWithKey f m1 m2).lookup k =
      match m1.lookup k with
      | none => m2.lookup k
      | some v1 =>
          match m2.lookup k with
          | none => some v1
          | some v2 => some (f k v1 v2) := by
  cases h1 : m1.lookup k with
  | none =>
      cases h2 : m2.lookup k with
      | some v2 => simp [fmergeWithKey, fmergeWithKeyRaw, h1, h2]
      | none => simp [fmergeWithKey, fmergeWithKeyRaw, h1, h2]
  | some v1 =>
      cases h2 : m2.lookup k with
      | some v2 => simp [fmergeWithKey, fmergeWithKeyRaw, h1, h2]
      | none => simp [fmergeWithKey, fmergeWithKeyRaw, h1, h2]

/-- Canonical-map witness for the first local `FLOOKUP_FMERGE_WITH_KEY`
parameter. -/
theorem holFmapAsFiniteSupportParamWitness_flookupFmergeWithKeyPair_m1
    {α β : Type} (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second local `FLOOKUP_FMERGE_WITH_KEY`
parameter. -/
theorem holFmapAsFiniteSupportParamWitness_flookupFmergeWithKeyPair_m2
    {α β : Type} (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

/-- HOL `FLOOKUP_FMERGE_WITH_KEY` at its local statement
    (`finite_mapScript.sml:1175-1182`): the lookup is the pair-case over the two
    operand lookups, using `OPTION_CHOICE` outside the two-present case.
    Length note: HOL is 8 lines (1175-1182); Lean is 15 lines plus two parameter
    witnesses (14 lines), 29 lines total (about 3.6x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FLOOKUP_FMERGE_WITH_KEY" 1175
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem flookupFmergeWithKeyPair {α β : Type} (f : α → β → β → β)
    (m1 : HolFiniteMapExact α β) (m2 : HolFiniteMapExact α β) (k : α) :
    (fmergeWithKey f m1 m2).lookup k =
      match (m1.lookup k, m2.lookup k) with
      | (some v1, some v2) => some (f k v1 v2)
      | (f1, f2) => f1 <|> f2 := by
  rw [flookupFmergeWithKey]
  cases h1 : m1.lookup k with
  | none =>
      cases h2 : m2.lookup k with
      | none => simp
      | some v2 => simp
  | some v1 =>
      cases h2 : m2.lookup k with
      | none => simp
      | some v2 => simp

/-- Canonical-map witness for the first `FMERGE_WITH_KEY_FEMPTY` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmergeWithKey_empty_m2
    {α β : Type} (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

/-- Canonical-map witness for the second `FMERGE_WITH_KEY_FEMPTY` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmergeWithKey_empty_m1
    {α β : Type} (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- HOL `FMERGE_WITH_KEY_FEMPTY`: merging with the empty map leaves the
other map unchanged.
Length note: HOL is 6 lines (1187-1192). Lean is 36 lines including the two
parameter witnesses (about 6x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FMERGE_WITH_KEY_FEMPTY"
  (fmap_as_finite_support_parameters := [m2, m1])]
theorem fmergeWithKey_empty {α β : Type} (f : α → β → β → β)
    (m2 : HolFiniteMapExact α β) (m1 : HolFiniteMapExact α β) :
    fmergeWithKey f empty m2 = m2 ∧ fmergeWithKey f m1 empty = m1 := by
  constructor
  · apply HolFiniteMapExact.ext_lookup
    intro k
    rw [flookupFmergeWithKey]
    cases m2.lookup k with
    | some v => simp [HolFiniteMapExact.lookup_empty]
    | none => simp [HolFiniteMapExact.lookup_empty]
  · apply HolFiniteMapExact.ext_lookup
    intro k
    rw [flookupFmergeWithKey]
    cases m1.lookup k with
    | some v => simp [HolFiniteMapExact.lookup_empty]
    | none => simp [HolFiniteMapExact.lookup_empty]

/-- Canonical-map witness for the first `FMERGE_WITH_KEY_FUPDATE` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmergeWithKey_fupdate_m1
    {α β : Type} (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second `FMERGE_WITH_KEY_FUPDATE` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmergeWithKey_fupdate_m2
    {α β : Type} (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

/-- HOL `FMERGE_WITH_KEY_FUPDATE`: merging an updated left map combines the
updated value with the right map at the same key.
Length note: HOL is 8 lines (1229-1236). Lean is 39 lines including the two
parameter witnesses (about 4.9x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FMERGE_WITH_KEY_FUPDATE"
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem fmergeWithKey_fupdate {α β : Type} [DecidableEq α]
    (f : α → β → β → β) (m1 : HolFiniteMapExact α β) (k : α) (v1 : β)
    (m2 : HolFiniteMapExact α β) :
    fmergeWithKey f (m1.updateEq (k, v1)) m2 =
      (fmergeWithKey f m1 m2).updateEq
        (k, match m2.lookup k with
          | none => v1
          | some v2 => f k v1 v2) := by
  classical
  apply HolFiniteMapExact.ext_lookup
  intro q
  simp only [flookupFmergeWithKey, HolFiniteMapExact.lookup_updateEq,
    FUPDATE_HOL]
  by_cases hq : q = k
  · subst hq
    cases m2.lookup q with
    | none => simp
    | some v2 => simp
  · simp only [hq, ite_false]

end Flapjack.HolFiniteMapExact
