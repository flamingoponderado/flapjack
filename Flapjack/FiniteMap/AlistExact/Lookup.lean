module

public import Flapjack.HolRef

@[expose] public section

/-! Association-list lookup from the pinned HOL alist theory. -/
namespace Flapjack

/-- HOL association-list lookup, using propositional key equality. The test
reverses HOL's equality operands, which does not change the result. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_def"]
noncomputable def holALookup {K V : Type} (entries : List (K × V)) (key : K) : Option V :=
  open Classical in
  match entries with
  | [] => none
  | (entryKey, value) :: rest => if key = entryKey then some value else holALookup rest key

/-- Lookup in an appended association list first searches the left side. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_APPEND"]
theorem holALookup_append {K V : Type} (left right : List (K × V)) (key : K) :
    holALookup (left ++ right) key =
      match holALookup left key with
      | none => holALookup right key
      | some value => some value := by
  classical
  induction left with
  | nil => simp [holALookup]
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases same : key = entryKey <;> simp [holALookup, same, ih]

/-- Original `ALOOKUP_EXISTS_IFF`: lookup succeeds exactly on a listed key. -/
@[hol "cakeml/misc/miscScript.sml" "ALOOKUP_EXISTS_IFF"]
theorem holALookup_exists_iff {K V : Type} (alist : List (K × V)) (k : K) :
    (∃ v, holALookup alist k = some v) ↔ ∃ v, (k, v) ∈ alist := by
  classical
  induction alist with
  | nil => simp [holALookup]
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases same : k = entryKey
    · subst k
      simp [holALookup]
    · simp [holALookup, same, ih]

/-- Core association-list lookup succeeds exactly at a listed key. This
Flapjack helper connects native lookup with key-domain reasoning used in the
HOL proofs; it is not a port of a theorem about HOL ALOOKUP. Native lookup
uses the BEq instance derived from the stated DecidableEq instance. -/
theorem lookup_exists_iff_mem_keys {K V : Type} [DecidableEq K]
    (entries : List (K × V)) (key : K) :
    (∃ value, entries.lookup key = some value) ↔ key ∈ entries.map Prod.fst := by
  rw [← Option.isSome_iff_exists, List.lookup_isSome_iff, List.mem_map]
  constructor
  · rintro ⟨p, mem, h⟩
    exact ⟨p, mem, (beq_iff_eq.mp h).symm⟩
  · rintro ⟨p, mem, rfl⟩
    exact ⟨p, mem, beq_self_eq_true _⟩

/-- A successful association-list lookup identifies an actual list member. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_MEM"]
theorem holALookup_member {K V : Type} (entries : List (K × V)) (key : K) (value : V)
    (found : holALookup entries key = some value) : (key, value) ∈ entries := by
  classical
  induction entries with
  | nil => simp [holALookup] at found
  | cons entry rest ih =>
    obtain ⟨entryKey, entryValue⟩ := entry
    by_cases same : key = entryKey
    · subst entryKey
      simp [holALookup] at found
      subst entryValue
      simp
    · simp [holALookup, same] at found
      exact List.mem_cons_of_mem _ (ih found)

/-- A member of an association list with distinct keys is found by lookup. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_ALL_DISTINCT_MEM"]
theorem holALookup_of_distinct_member {K V : Type} (entries : List (K × V)) (key : K) (value : V)
    (h : (entries.map Prod.fst).Nodup ∧ (key, value) ∈ entries) :
    holALookup entries key = some value := by
  classical
  induction entries with
  | nil => simp at h
  | cons entry rest ih =>
    obtain ⟨entryKey, entryValue⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons, Prod.mk.injEq] at h
    obtain ⟨⟨outside, distinct⟩, member⟩ := h
    by_cases same : key = entryKey
    · subst entryKey
      rcases member with ⟨_, rfl⟩ | member
      · simp [holALookup]
      · exact False.elim (outside (List.mem_map.mpr ⟨(key, value), member, rfl⟩))
    · rcases member with ⟨equal, _⟩ | member
      · exact (same equal).elim
      · simpa [holALookup, same] using ih ⟨distinct, member⟩

/-- Original `ALOOKUP_MAP_FST_INJ_SOME` (`cakeml/misc/miscScript.sml:3547`):
looking up `x` succeeds with `y`, and `f` is injective on the listed keys, so
looking up `f x` in the `Prod.map f g` image succeeds with `g y`. -/
@[hol "cakeml/misc/miscScript.sml" "ALOOKUP_MAP_FST_INJ_SOME"]
theorem alookupMapFstInjSome {α β γ δ : Type} (ls : List (α × β)) (x : α) (y : β)
    (f : α → γ) (g : β → δ) :
    (holALookup ls x = some y ∧
      (∀ x', (holALookup ls x').isSome ∧ f x' = f x → x = x')) →
    holALookup (ls.map (Prod.map f g)) (f x) = some (g y) := by
  induction ls with
  | nil =>
    intro h
    simp [holALookup] at h
  | cons entry rest ih =>
    intro h
    obtain ⟨entryKey, value⟩ := entry
    by_cases hx : x = entryKey
    · subst hx
      simp only [holALookup] at h
      obtain ⟨hy, _⟩ := h
      simp at hy
      subst hy
      simp [holALookup]
    · have hne : ¬ (f x = f entryKey) := by
        intro hf
        have hsome : (holALookup ((entryKey, value) :: rest) entryKey).isSome := by
          simp [holALookup]
        exact hx (h.2 entryKey ⟨hsome, hf.symm⟩)
      simp only [holALookup, ite_eq_right hx] at h
      have hinj : ∀ x', (holALookup rest x').isSome ∧ f x' = f x → x = x' := by
        intro x' hx'
        refine h.2 x' ⟨?_, hx'.2⟩
        by_cases he : x' = entryKey
        · simp [ite_eq_left he]
        · simp [ite_eq_right he, hx'.1]
      have hres := ih ⟨h.1, hinj⟩
      simp only [List.map_cons, holALookup, Prod.map]
      rw [ite_eq_right hne]
      exact hres

/-- Flapjack infrastructure: an association list and its reverse have the same
key set, so a lookup succeeds on one exactly when it succeeds on the other.
Supports the `FUPDATE_LIST` lookup laws; not a HOL declaration. -/
theorem holALookup_reverse_exists {K V : Type} (entries : List (K × V)) (key : K) :
    (∃ value, holALookup entries.reverse key = some value) ↔
      ∃ value, holALookup entries key = some value := by
  simp only [holALookup_exists_iff, List.mem_reverse]

/-- Flapjack infrastructure: reversing an association list does not change
whether a lookup fails. Supports the `FUPDATE_LIST` lookup laws; not a HOL
declaration. -/
theorem holALookup_reverse_none {K V : Type} (entries : List (K × V)) (key : K) :
    holALookup entries.reverse key = none ↔ holALookup entries key = none := by
  constructor
  · intro h
    cases hk : holALookup entries key with
    | none => rfl
    | some value =>
      obtain ⟨w, hw⟩ := (holALookup_reverse_exists entries key).mpr ⟨value, hk⟩
      rw [h] at hw
      simp at hw
  · intro h
    cases hk : holALookup entries.reverse key with
    | none => rfl
    | some value =>
      obtain ⟨w, hw⟩ := (holALookup_reverse_exists entries key).mp ⟨value, hk⟩
      rw [h] at hw
      simp at hw

/-- Flapjack infrastructure: appending an association list whose lookup fails
leaves the lookup result unchanged. Supports the `FUPDATE_LIST` lookup laws;
not a HOL declaration. -/
theorem holALookup_append_none_right {K V : Type} (left right : List (K × V)) (key : K)
    (h : holALookup right key = none) :
    holALookup (left ++ right) key = holALookup left key := by
  rw [holALookup_append, h]
  cases hl : holALookup left key with
  | none => rfl
  | some value => rfl

/-- Flapjack infrastructure: lookup in the reverse of a list with a new head
either finds the new head's value or falls back to the reversed tail. Supports
the `FUPDATE_LIST` lookup laws; not a HOL declaration. -/
theorem holALookup_reverse_cons_some {K V : Type} (key : K) (value : V)
    (rest : List (K × V)) (target : V) :
    holALookup ((key, value) :: rest).reverse key = some target ↔
      holALookup rest.reverse key = some target ∨
        (holALookup rest.reverse key = none ∧ value = target) := by
  rw [List.reverse_cons, holALookup_append]
  have hsingle : holALookup [(key, value)] key = some value := by simp [holALookup]
  rw [hsingle]
  cases hA : holALookup rest.reverse key with
  | none => simp
  | some w => simp

/-- Original `ALOOKUP_ZIP_MAP_SND`: looking up a key in a zipped association
list whose second components are mapped is the mapped lookup of the un-mapped
list. HOL states the function equality `ALOOKUP (ZIP(l1,MAP f l2)) =
OPTION_MAP f o ALOOKUP (ZIP(l1,l2))`; here `OPTION_MAP f o` is the pointwise
function `fun k => (…).map f` and HOL's explicit (vacuous) `k` is kept with its
independent type `γ` as `_key`. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_ZIP_MAP_SND"]
theorem holALookup_zip_map_snd {α β γ δ : Type} (l1 : List α) (l2 : List β)
    (_key : γ) (f : β → δ) (hlen : l1.length = l2.length) :
    holALookup (l1.zip (l2.map f)) = (fun k => (holALookup (l1.zip l2) k).map f) := by
  classical
  funext k
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b l2 =>
      simp only [List.zip_cons_cons, List.map_cons, holALookup]
      by_cases hk : k = a
      · simp [hk]
      · simp only [hk, ite_false]
        exact ih l2 (by simpa using hlen)

/-- HOL `ALOOKUP_FAILS`: a lookup fails exactly when no entry carries the key. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_FAILS"]
theorem holALookup_fails {K V : Type} (entries : List (K × V)) (key : K) :
    holALookup entries key = none ↔ ∀ k v, (k, v) ∈ entries → k ≠ key := by
  induction entries with
  | nil => simp [holALookup]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases hk : key = k
    · subst hk
      simp only [holALookup, ite_eq_left]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        exact absurd rfl (h key v (by simp))
    · simp only [holALookup, ite_eq_right hk]
      constructor
      · intro h k' v' hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem
        · intro hkeq
          exact hk hkeq.symm
        · exact ih.mp h k' v' hmem
      · intro h
        exact ih.mpr (fun k' v' hmem => h k' v' (by simp [hmem]))

end Flapjack
