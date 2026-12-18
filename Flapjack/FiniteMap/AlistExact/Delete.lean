module

public import Flapjack.FiniteMap.AlistExact.Update

@[expose] public section

/-! Association-list key deletion from the pinned HOL `alist` theory, and its
interaction with the key update of `AlistExact/Update.lean`. -/
namespace Flapjack

open Classical in
/-- HOL association-list key deletion: keep every entry whose key differs. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ADELKEY_def"]
noncomputable def adelKey {K V : Type} (k : K) (alist : List (K × V)) : List (K × V) :=
  alist.filter (fun p => p.1 ≠ k)

open Classical in
/-- Membership in the deleted list is membership at a different key. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "MEM_ADELKEY"]
theorem mem_adelKey {K V : Type} (al : List (K × V)) (k1 : K) (v : V) (k2 : K) :
    (k1, v) ∈ adelKey k2 al ↔ k1 ≠ k2 ∧ (k1, v) ∈ al := by
  classical
  induction al with
  | nil => simp [adelKey]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k2
    · have hf : adelKey k2 ((a, b) :: rest) = adelKey k2 rest := by simp [adelKey, h]
      rw [hf, ih]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hmem⟩
        exact ⟨hne, Or.inr hmem⟩
      · rintro ⟨hne, heq | hmem⟩
        · obtain ⟨hk1, _⟩ := heq
          exact absurd (by
            rw [hk1]
            exact h) hne
        · exact ⟨hne, hmem⟩
    · have hf : adelKey k2 ((a, b) :: rest) = (a, b) :: adelKey k2 rest := by
        simp [adelKey, h]
      rw [hf]
      simp only [List.mem_cons, Prod.mk.injEq]
      rw [ih]
      constructor
      · rintro (⟨hk1, hv⟩ | ⟨hne, hmem⟩)
        · have hne' : k1 ≠ k2 := by
            rintro heq
            exact h (by rw [← hk1, heq])
          exact ⟨hne', Or.inl ⟨hk1, hv⟩⟩
        · exact ⟨hne, Or.inr hmem⟩
      · rintro ⟨hne, ⟨hk1, hv⟩ | hmem⟩
        · exact Or.inl ⟨hk1, hv⟩
        · exact Or.inr ⟨hne, hmem⟩

open Classical in
/-- Lookup after deleting one key: only the deleted key's own lookup is lost. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ALOOKUP_ADELKEY"]
theorem adelKey_alookup {K V : Type} (al : List (K × V)) (k1 : K) (k2 : K) :
    holALookup (adelKey k1 al) k2 = if k1 = k2 then none else holALookup al k2 := by
  classical
  induction al with
  | nil => simp [adelKey, holALookup]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases h1 : a = k1
    · have hf : adelKey k1 ((a, b) :: rest) = adelKey k1 rest := by simp [adelKey, h1]
      rw [hf, ih]
      by_cases h2 : k1 = k2
      · simp [h2]
      · have hne : ¬(k2 = a) := by
          intro h
          exact h2 (by rw [h, h1])
        simp [holALookup, h2, hne]
    · have hf : adelKey k1 ((a, b) :: rest) = (a, b) :: adelKey k1 rest := by
        simp [adelKey, h1]
      rw [hf]
      by_cases h2 : k2 = a
      · simp [holALookup, h2]
        exact Ne.symm h1
      · simp [holALookup, h2, ih]

open Classical in
/-- Deleting a key commutes with updating that same key. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ADELKEY_AFUPDKEY_same"]
theorem adelKey_afUpdKey_same {K V : Type} (fd : K) (f : V → V) (ls : List (K × V)) :
    adelKey fd (afUpdKey fd f ls) = adelKey fd ls := by
  classical
  induction ls with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : fd = a
    · simp [afUpdKey, h, adelKey]
    · have ha : ¬(a = fd) := Ne.symm h
      have keep : adelKey fd ((a, b) :: afUpdKey fd f rest) =
          (a, b) :: adelKey fd (afUpdKey fd f rest) := by
        simp [adelKey, ha]
      have keep' : adelKey fd ((a, b) :: rest) = (a, b) :: adelKey fd rest := by
        simp [adelKey, ha]
      rw [show afUpdKey fd f ((a, b) :: rest) = (a, b) :: afUpdKey fd f rest by
        simp [afUpdKey, h]]
      rw [keep, keep', ih]

open Classical in
/-- Deleting a key leaves the list unchanged exactly when no entry has it. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ADELKEY_unchanged"]
theorem adelKey_unchanged {K V : Type} (x : K) (ls : List (K × V)) :
    adelKey x ls = ls ↔ x ∉ ls.map Prod.fst := by
  classical
  constructor
  · intro h mem
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp mem
    obtain ⟨k1, v⟩ := p
    have hk1 : k1 = x := hfst
    have hmem : (k1, v) ∈ adelKey x ls := by
      rw [h]
      exact hp
    have hk := (mem_adelKey ls k1 v x).mp hmem
    exact hk.1 hk1
  · intro hnot
    induction ls with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      have ha : a ≠ x := by
        intro h
        exact hnot (List.mem_map.mpr ⟨(a, b), by simp, h⟩)
      have hrest : x ∉ rest.map Prod.fst := by
        intro h
        obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
        exact hnot (List.mem_map.mpr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩)
      have keep : adelKey x ((a, b) :: rest) = (a, b) :: adelKey x rest := by
        simp [adelKey, ha]
      rw [keep, ih hrest]

open Classical in
/-- Deleting one key commutes with updating a different key. -/
@[hol "HOL/src/finite_maps/alistScript.sml" "ADELKEY_AFUPDKEY"]
theorem adelKey_afUpdKey {K V : Type} (ls : List (K × V)) (f : V → V) (x y : K)
    (distinct : x ≠ y) :
    adelKey x (afUpdKey y f ls) = afUpdKey y f (adelKey x ls) := by
  classical
  induction ls with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : a = x
    · have hy : a ≠ y := by
        intro h
        exact distinct (by rw [← hx, h])
      have hya : ¬(y = a) := Ne.symm hy
      rw [show afUpdKey y f ((a, b) :: rest) = (a, b) :: afUpdKey y f rest by
        simp [afUpdKey, hya]]
      rw [show adelKey x ((a, b) :: afUpdKey y f rest) = adelKey x (afUpdKey y f rest) by
        simp [adelKey, hx]]
      rw [show adelKey x ((a, b) :: rest) = adelKey x rest by simp [adelKey, hx]]
      exact ih
    · by_cases hy : a = y
      · have hyx : ¬(y = x) := by
          intro h
          exact distinct h.symm
        rw [show afUpdKey y f ((a, b) :: rest) = (y, f b) :: rest by simp [afUpdKey, hy]]
        rw [show adelKey x ((y, f b) :: rest) = (y, f b) :: adelKey x rest by
          simp [adelKey, hyx]]
        rw [show adelKey x ((a, b) :: rest) = (a, b) :: adelKey x rest by simp [adelKey, hx]]
        rw [show afUpdKey y f ((a, b) :: adelKey x rest) = (y, f b) :: adelKey x rest by
          simp [afUpdKey, hy]]
      · have hya : ¬(y = a) := Ne.symm hy
        rw [show afUpdKey y f ((a, b) :: rest) = (a, b) :: afUpdKey y f rest by
          simp [afUpdKey, hya]]
        rw [show adelKey x ((a, b) :: afUpdKey y f rest) =
            (a, b) :: adelKey x (afUpdKey y f rest) by simp [adelKey, hx]]
        rw [show adelKey x ((a, b) :: rest) = (a, b) :: adelKey x rest by simp [adelKey, hx]]
        rw [show afUpdKey y f ((a, b) :: adelKey x rest) =
            (a, b) :: afUpdKey y f (adelKey x rest) by simp [afUpdKey, hya]]
        rw [ih]

end Flapjack
