module

public import Flapjack.Pancake.Semantics.PanCommonProps
public import Flapjack.FiniteMap.Exact
public import Flapjack.Misc.SetToList

@[expose] public section

/-! `pan_commonPropsScript.sml` maximum-of-set and map-to-association-list facts. -/

namespace Flapjack

/-- Flapjack rendering of HOL's `pred_set$MAX_SET` for finite natural sets:
    on a finite set it returns the unique maximum (zero for the empty set), as
    forced by `MAX_SET_DEF`; on infinite sets HOL leaves `MAX_SET` unspecified
    and this rendering returns `maxList [] = 0`. -/
noncomputable def maxSet (s : Set Nat) : Nat :=
  maxList (setToList s)

/-- Exact port of HOL `max_set_MAX_LIST`
    (`cakeml/pancake/semantics/pan_commonPropsScript.sml:631`):
    `MAX_SET (set xs) = MAX_LIST xs`.  `set xs` is the predicate set
    `{x | x ∈ xs}`; `setToList` agrees with `SET_TO_LIST` on the finite domain.
    Length note: HOL is 10 lines from the Theorem line through QED (631-640);
    Lean is 19 lines for the theorem plus the 2-line `maxSet` helper (21 lines
    total, about 2.1x, disclosed over 2x). -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "max_set_MAX_LIST"]
theorem maxSetSetOfMem (xs : List Nat) :
    maxSet {x : Nat | x ∈ xs} = maxList xs := by
  unfold maxSet
  have hfin : ({x : Nat | x ∈ xs} : Set Nat).Finite := List.finite_toSet xs
  apply le_antisymm
  · have hbound : ∀ y ∈ setToList {x : Nat | x ∈ xs}, y ≤ maxList xs := by
      intro y hy
      have hmem : y ∈ {x : Nat | x ∈ xs} :=
        (mem_setToList _ hfin y).mp hy
      exact maxList_ge_of_mem xs y hmem
    exact maxList_intro (setToList {x : Nat | x ∈ xs})
      (fun y => y ≤ maxList xs) ⟨Nat.zero_le _, hbound⟩
  · have hmemall : ∀ x ∈ xs, x ∈ setToList {y : Nat | y ∈ xs} := by
      intro x hx
      exact (mem_setToList _ hfin x).mpr hx
    have hbound : ∀ x ∈ xs, x ≤ maxList (setToList {y : Nat | y ∈ xs}) :=
      fun x hx => maxList_ge_of_mem _ x (hmemall x hx)
    exact maxList_intro xs (fun x => x ≤ maxList (setToList {y : Nat | y ∈ xs}))
      ⟨Nat.zero_le _, hbound⟩

/-- Exact port of HOL `max_set_count_length`
    (`cakeml/pancake/semantics/pan_commonPropsScript.sml:699`):
    `MAX_SET (count n) = n - 1`.  HOL `count n` is `{x | x < n}`, Lean
    `Set.Iio n`; the proof rewrites it to `set (List.range n)`. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "max_set_count_length"]
theorem maxSetCountLength (n : Nat) : maxSet (Set.Iio n) = n - 1 := by
  have hset : Set.Iio n = {x : Nat | x ∈ List.range n} := by
    ext x
    simp [List.mem_range, Set.mem_Iio]
  rw [hset, maxSetSetOfMem]
  exact maxList_range n

private theorem finiteLookupDomain {α β : Type} (fm : HolFiniteMapExact α β) :
    ({k : α | fm.lookup k ≠ none} : Set α).Finite := by
  obtain ⟨keys, hkeys⟩ := fm.finiteSupport
  exact (List.finite_toSet keys).subset (fun k hk => hkeys k hk)

/-- Flapjack rendering of HOL `alist$fmap_to_alist` on the canonical
    finite-support carrier: enumerate the defined domain with `setToList` and
    map every defined key to its value. -/
noncomputable def fmapToAlist {α β : Type} (fm : HolFiniteMapExact α β) :
    List (α × β) :=
  (setToList {k : α | fm.lookup k ≠ none}).filterMap fun k =>
    (fm.lookup k).map fun v => (k, v)

private theorem mapFst_filterMap_lookup {α β : Type} (keys : List α)
    (fm : HolFiniteMapExact α β) (hkeys : ∀ k ∈ keys, fm.lookup k ≠ none) :
    ((keys.filterMap fun k => (fm.lookup k).map fun v => (k, v)).map Prod.fst) = keys := by
  revert hkeys
  induction keys with
  | nil =>
      intro _
      simp
  | cons k ks ih =>
      intro hkeys
      have hk : fm.lookup k ≠ none := hkeys k List.mem_cons_self
      have hks : ∀ x ∈ ks, fm.lookup x ≠ none :=
        fun x hx => hkeys x (List.mem_cons_of_mem k hx)
      simp only [List.filterMap_cons]
      cases hv : fm.lookup k with
      | none => exact absurd hv hk
      | some v =>
          simp only [Option.map_some, List.map_cons, List.cons.injEq, true_and]
          exact ih hks

private theorem mapFst_fmapToAlist {α β : Type} (fm : HolFiniteMapExact α β) :
    (fmapToAlist fm).map Prod.fst = setToList {k : α | fm.lookup k ≠ none} := by
  unfold fmapToAlist
  have hkeys : ∀ k ∈ setToList {k : α | fm.lookup k ≠ none},
      fm.lookup k ≠ none := by
    intro k hk
    exact (mem_setToList _ (finiteLookupDomain fm) k).mp hk
  exact mapFst_filterMap_lookup _ fm hkeys

private theorem holFiniteMapExactExt {α β : Type}
    {left right : HolFiniteMapExact α β} (h : left.lookup = right.lookup) :
    left = right := by
  obtain ⟨lleft, pleft⟩ := left
  obtain ⟨lright, pright⟩ := right
  simp only at h
  subst h
  rfl

private theorem lookup_updateListEq_of_mem_nodup {α β : Type} [DecidableEq α]
    (base : α → Option β) (entries : List (α × β)) (key : α) (value : β)
    (hnodup : (entries.map Prod.fst).Nodup) (hentry : (key, value) ∈ entries) :
    FUPDATE_LIST_HOL base entries key = some value := by
  induction entries generalizing base with
  | nil => simp at hentry
  | cons entry entries ih =>
      rcases entry with ⟨k, v⟩
      have hnodup' := List.nodup_cons.mp hnodup
      have hknot : k ∉ entries.map Prod.fst := hnodup'.1
      have htailnodup : (entries.map Prod.fst).Nodup := hnodup'.2
      rw [FUPDATE_LIST_HOL_cons]
      simp only [List.mem_cons, Prod.mk.injEq] at hentry
      rcases hentry with hhead | htail
      · rcases hhead with ⟨rfl, rfl⟩
        have hlookup := FLOOKUP_FUPDATE_LIST_HOL_not_mem
          (FUPDATE_HOL base (key, value)) entries key hknot
        simpa [FLOOKUP, FUPDATE_HOL] using hlookup
      · exact ih (FUPDATE_HOL base (k, v)) htailnodup htail

/-- Exact port of HOL `fmap_to_alist_eq_fm`
    (`cakeml/pancake/semantics/pan_commonPropsScript.sml:813`):
    `FEMPTY |++ MAP (λ(x,y).(x,y)) (fmap_to_alist fm) = fm`.  The Lean
    conclusion is the single canonical finite-map equality, with HOL's
    `MAP (λ(x,y).(x,y))` written as
    `(fmapToAlist fm).map (fun (x, y) => (x, y))`, witnessed at the
    lookup level by `holFmapAsFiniteSupportEqualityWitness_fmapToAlistEqFm`.
    The enumeration order is Lean's `setToList` choice and does not affect
    the resulting map or this equality.
    Length note: HOL is 13 lines from the Theorem line through QED
    (813-825); Lean is 54 lines for the theorem and 146 lines in this module's
    helper-and-proof section including the private helpers, `fmapToAlist` and
    the witness (about 11.2x, disclosed over 2x). -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fmap_to_alist_eq_fm"
  (fmap_as_finite_support_equality)]
theorem fmapToAlistEqFm {α β : Type} [DecidableEq α]
    (fm : HolFiniteMapExact α β) :
    HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
      ((fmapToAlist fm).map (fun (x, y) => (x, y))) = fm := by
  have hmap : (fmapToAlist fm).map (fun (x, y) => (x, y)) = fmapToAlist fm :=
    List.map_id'' (fun p => by cases p with | mk _ _ => rfl) (fmapToAlist fm)
  rw [hmap]
  apply holFiniteMapExactExt
  funext key
  have hkeys := mapFst_fmapToAlist fm
  have hnodup : ((fmapToAlist fm).map Prod.fst).Nodup := by
    rw [hkeys, setToList, dite_eq_left (finiteLookupDomain fm)]
    exact Finset.nodup_toList _
  cases hval : fm.lookup key with
  | none =>
      have hnotmem : key ∉ (fmapToAlist fm).map Prod.fst := by
        rw [hkeys]
        intro hm
        have hdom : key ∈ {k : α | fm.lookup k ≠ none} :=
          (mem_setToList _ (finiteLookupDomain fm) key).mp hm
        exact hdom hval
      change FLOOKUP (FUPDATE_LIST_HOL (fun _ => none) (fmapToAlist fm)) key = none
      rw [FLOOKUP_FUPDATE_LIST_HOL_not_mem _ _ _ hnotmem]
      rfl
  | some v =>
      have hmemdom : key ∈ {k : α | fm.lookup k ≠ none} := by
        simp [hval]
      have hkeyset : key ∈ (fmapToAlist fm).map Prod.fst := by
        rw [hkeys]
        exact (mem_setToList _ (finiteLookupDomain fm) key).mpr hmemdom
      rcases List.mem_map.mp hkeyset with ⟨entry, hentry, hfst⟩
      have hfst' : entry.1 = key := by simpa [Prod.fst] using hfst
      have hentryval : entry.2 = v := by
        have hspec : ∀ e ∈ fmapToAlist fm, fm.lookup e.1 = some e.2 := by
          intro e he
          unfold fmapToAlist at he
          rw [List.mem_filterMap] at he
          obtain ⟨k, hk, hke⟩ := he
          cases hv : fm.lookup k with
          | none => simp [hv] at hke
          | some w =>
              rw [hv] at hke
              injection hke with hpair
              cases hpair
              exact hv
        have hspec' := hspec entry hentry
        rw [hfst', hval] at hspec'
        exact Option.some.inj hspec'.symm
      have hentrykey : (key, v) ∈ fmapToAlist fm := by
        have heq : entry = (key, v) := Prod.ext hfst' hentryval
        simpa [heq] using hentry
      change FLOOKUP (FUPDATE_LIST_HOL (fun _ => none) (fmapToAlist fm)) key = some v
      exact lookup_updateListEq_of_mem_nodup (fun _ => none) (fmapToAlist fm)
        key v hnodup hentrykey

/-- Unconditional lookup witness for `fmapToAlistEqFm` at the same universally
    bound key. -/
theorem holFmapAsFiniteSupportEqualityWitness_fmapToAlistEqFm
    {α β : Type} [DecidableEq α] (fm : HolFiniteMapExact α β) (key : α) :
    (HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
      ((fmapToAlist fm).map (fun (x, y) => (x, y)))).lookup key = fm.lookup key := by
  rw [fmapToAlistEqFm]

end Flapjack
