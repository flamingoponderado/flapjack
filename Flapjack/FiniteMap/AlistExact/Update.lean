module

public import Flapjack.FiniteMap.AlistExact.Lookup
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Association-list key update from the pinned HOL `alist` theory, with the
two `miscScript` element laws stated over the same update. -/
namespace Flapjack

open Classical in
/-- HOL association-list key update: the first entry with key `k` gets value
`f v` (and its key normalised to `k`), later entries are left untouched. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_def"]
noncomputable def afUpdKey {K V : Type} (k : K) (f : V → V) : List (K × V) → List (K × V)
  | [] => []
  | (entryKey, value) :: rest =>
    if k = entryKey then (k, f value) :: rest
    else (entryKey, value) :: afUpdKey k f rest

open Classical in
/-- Updating one key leaves every other key's lookup unchanged. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_ALOOKUP"]
theorem afUpdKey_alookup {K V : Type} (k2 : K) (f : V → V) (al : List (K × V)) (k1 : K) :
    holALookup (afUpdKey k2 f al) k1 =
      match holALookup al k1 with
      | none => none
      | some v => if k1 = k2 then some (f v) else some v := by
  classical
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases hkk : k2 = entryKey
    · rw [show afUpdKey k2 f ((entryKey, value) :: rest) = (k2, f value) :: rest by
        simp [afUpdKey, hkk]]
      by_cases hk1 : k1 = k2
      · have hkey : k1 = entryKey := hk1.trans hkk
        have hke : entryKey = k2 := hkk.symm
        simp [holALookup, hkey, hke]
      · have hkey : k1 ≠ entryKey := by
          intro h
          exact hk1 (h.trans hkk.symm)
        simp [holALookup, hkey, hk1]
        cases holALookup rest k1 with
        | none => rfl
        | some v => rfl
    · rw [show afUpdKey k2 f ((entryKey, value) :: rest) =
          (entryKey, value) :: afUpdKey k2 f rest by simp [afUpdKey, hkk]]
      by_cases hk1 : k1 = entryKey
      · have hne : ¬(entryKey = k2) := by
          intro h
          exact hkk h.symm
        simp [holALookup, hk1, hne]
      · simp only [holALookup, ite_eq_right hk1]
        rw [ih]

/-- Updating one key preserves the key list (`MAP_FST_AFUPDKEY`). HOL's binder
names are swapped in the source: its `f` is the key and its `k` the function,
so the port keeps that order. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "MAP_FST_AFUPDKEY"]
theorem afUpdKey_map_fst {K V : Type} (f : K) (k : V → V) (alist : List (K × V)) :
    (afUpdKey f k alist).map Prod.fst = alist.map Prod.fst := by
  classical
  induction alist with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h : f = entryKey
    · simp [afUpdKey, h]
    · simp [afUpdKey, h, ih]

/-- A key update that fixes its target value leaves the association list
unchanged (`AFUPDKEY_unchanged`). -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_unchanged"]
theorem afUpdKey_unchanged {K V : Type} (k : K) (f : V → V) (al : List (K × V))
    (stable : ∀ v, holALookup al k = some v → f v = v) : afUpdKey k f al = al := by
  classical
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h : k = entryKey
    · have hv : f value = value := stable value (by simp [holALookup, h])
      simp [afUpdKey, h, hv]
    · have hrest : ∀ v, holALookup rest k = some v → f v = v := by
        intro v hv
        exact stable v (by simp [holALookup, h, hv])
      simp [afUpdKey, h, ih hrest]

/-- Two successive updates at the same key compose their functions
(`AFUPDKEY_o`). -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_o"]
theorem afUpdKey_comp {K V : Type} (k : K) (f1 f2 : V → V) (al : List (K × V)) :
    afUpdKey k f1 (afUpdKey k f2 al) = afUpdKey k (f1 ∘ f2) al := by
  classical
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h : k = entryKey
    · simp [afUpdKey, h]
    · simp [afUpdKey, h, ih]

/-- Two key updates agree when their functions agree on the current value
(`AFUPDKEY_eq`). -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_eq"]
theorem afUpdKey_eq {K V : Type} (k : K) (f1 : V → V) (al : List (K × V)) (f2 : V → V)
    (agree : ∀ v, holALookup al k = some v → f1 v = f2 v) :
    afUpdKey k f1 al = afUpdKey k f2 al := by
  classical
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h : k = entryKey
    · have hv : f1 value = f2 value := agree value (by simp [holALookup, h])
      simp [afUpdKey, h, hv]
    · have hrest : ∀ v, holALookup rest k = some v → f1 v = f2 v := by
        intro v hv
        exact agree v (by simp [holALookup, h, hv])
      simp [afUpdKey, h, ih hrest]

/-- Updating a key with the identity function changes nothing (`AFUPDKEY_I`). -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_I"]
theorem afUpdKey_id {K V : Type} (k : K) :
    afUpdKey k (fun v => v) = fun (al : List (K × V)) => al := by
  classical
  funext al
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h : k = entryKey
    · simp [afUpdKey, h]
    · simp [afUpdKey, h, ih]

/-- Updating one key preserves the association list's length
(`LENGTH_AFUPDKEY`). -/
@[hol "HOL/src/finite_maps/alistScript.sml" "LENGTH_AFUPDKEY"]
theorem afUpdKey_length {K V : Type} (ls : List (K × V)) (k : K) (f : V → V) :
    (afUpdKey k f ls).length = ls.length := by
  classical
  induction ls with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h : k = entryKey
    · simp [afUpdKey, h]
    · simp [afUpdKey, h, ih]

/-- Updates at distinct keys commute (`AFUPDKEY_comm`). -/
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_comm"]
theorem afUpdKey_comm {K V : Type} (k1 k2 : K) (f1 f2 : V → V) (al : List (K × V))
    (distinct : k1 ≠ k2) :
    afUpdKey k2 f2 (afUpdKey k1 f1 al) = afUpdKey k1 f1 (afUpdKey k2 f2 al) := by
  classical
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases h1 : k1 = entryKey
    · have h2 : k2 ≠ entryKey := by
        intro h
        exact distinct (by rw [h1, h])
      simp [afUpdKey, h1, h2]
    · by_cases h2 : k2 = entryKey
      · simp [afUpdKey, h1, h2]
      · simp [afUpdKey, h1, h2, ih]

/-- Updating a key preserves the first component of every in-bounds element.
    HOL's total `EL` is rendered by the reviewed `holEl`, which needs the
    element type inhabited; `K` and `V` are the binders carrying those
    instances. -/
@[hol "cakeml/misc/miscScript.sml" "FST_EL_AFUPDKEY"
  (total_function_inhabitants := [K, V])]
theorem fst_holEl_afUpdKey {K V : Type} [Nonempty K] [Nonempty V] (n : Nat)
    (ls : List (K × V)) (k : K) (f : V → V) (bound : n < ls.length) :
    Prod.fst (holEl n (afUpdKey k f ls)) = Prod.fst (holEl n ls) := by
  classical
  induction ls generalizing n with
  | nil => simp at bound
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    cases n with
    | zero =>
      by_cases h : k = entryKey
      · rw [show afUpdKey k f ((entryKey, value) :: rest) = (k, f value) :: rest by
          simp [afUpdKey, h]]
        simp only [holEl, holHd]
        exact h
      · rw [show afUpdKey k f ((entryKey, value) :: rest) =
            (entryKey, value) :: afUpdKey k f rest by simp [afUpdKey, h]]
        simp only [holEl, holHd]
    | succ m =>
      have hm : m < rest.length := by simpa using bound
      by_cases h : k = entryKey
      · rw [show afUpdKey k f ((entryKey, value) :: rest) = (k, f value) :: rest by
          simp [afUpdKey, h]]
        simp only [holEl, List.tail_cons]
      · rw [show afUpdKey k f ((entryKey, value) :: rest) =
            (entryKey, value) :: afUpdKey k f rest by simp [afUpdKey, h]]
        simp only [holEl, List.tail_cons]
        exact ih m hm

/-- An in-bounds element whose key differs is unchanged by a key update.
    HOL's total `EL` is rendered by the reviewed `holEl`; `K` and `V` are the
    binders carrying its `Nonempty` instances. -/
@[hol "cakeml/misc/miscScript.sml" "EL_AFUPDKEY_unchanged"
  (total_function_inhabitants := [K, V])]
theorem holEl_afUpdKey_unchanged {K V : Type} [Nonempty K] [Nonempty V] (n : Nat)
    (ls : List (K × V)) (k : K) (f : V → V)
    (premises : n < ls.length ∧ Prod.fst (holEl n ls) ≠ k) :
    holEl n (afUpdKey k f ls) = holEl n ls := by
  classical
  induction ls generalizing n with
  | nil =>
    obtain ⟨bound, _⟩ := premises
    simp at bound
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    obtain ⟨bound, different⟩ := premises
    cases n with
    | zero =>
      by_cases h : k = entryKey
      · exfalso
        exact different (by
          simp only [holEl, holHd]
          exact h.symm)
      · rw [show afUpdKey k f ((entryKey, value) :: rest) =
            (entryKey, value) :: afUpdKey k f rest by simp [afUpdKey, h]]
        simp only [holEl, holHd]
    | succ m =>
      have hm : m < rest.length := by simpa using bound
      have hdiff : Prod.fst (holEl m rest) ≠ k := by
        intro hc
        exact different (by simpa only [holEl, List.tail_cons] using hc)
      by_cases h : k = entryKey
      · rw [show afUpdKey k f ((entryKey, value) :: rest) = (k, f value) :: rest by
          simp [afUpdKey, h]]
        simp only [holEl, List.tail_cons]
      · rw [show afUpdKey k f ((entryKey, value) :: rest) =
            (entryKey, value) :: afUpdKey k f rest by simp [afUpdKey, h]]
        simp only [holEl, List.tail_cons]
        exact ih m ⟨hm, hdiff⟩

end Flapjack
