import Flapjack.FiniteMap.AlistExact.Update

namespace Flapjack

open Classical in
@[hol "HOL/src/finite_maps/alistScript.sml" "ADELKEY_def"]
noncomputable def adelKey {K V : Type} (k : K) (alist : List (K × V)) : List (K × V) :=
  alist.filter (fun p => p.1 ≠ k)

open Classical in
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
          exact absurd (by rw [hk1]; exact h) hne
        · exact ⟨hne, hmem⟩
    · have hf : adelKey k2 ((a, b) :: rest) = (a, b) :: adelKey k2 rest := by
        simp [adelKey, h]
      rw [hf]
      simp only [List.mem_cons, Prod.mk.injEq]
      rw [ih]
      constructor
      · rintro (⟨hk1, hv⟩ | ⟨hne, hmem⟩)
        · exact ⟨by rintro heq; exact h (by rw [← hk1, heq]), Or.inl ⟨hk1, hv⟩⟩
        · exact ⟨hne, Or.inr hmem⟩
      · rintro ⟨hne, ⟨hk1, hv⟩ | hmem⟩
        · exact Or.inl ⟨hk1, hv⟩
        · exact Or.inr ⟨hne, hmem⟩

open Classical in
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
      · simp [holALookup, h2]
      · have hne : ¬(k2 = a) := by
          intro h
          exact h2 (by rw [h, h1])
        simp [holALookup, h2, hne]
    · have hf : adelKey k1 ((a, b) :: rest) = (a, b) :: adelKey k1 rest := by
        simp [adelKey, h1]
      rw [hf]
      by_cases h2 : k2 = a
      · have hne : ¬(k1 = k2) := by
          intro h
          exact h1 (by rw [h]; exact h2.symm)
        simp [holALookup, h2, hne]
      · simp [holALookup, h2, ih]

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
    · simp [afUpdKey, h, adelKey, ih]

open Classical in
@[hol "HOL/src/finite_maps/alistScript.sml" "ADELKEY_unchanged"]
theorem adelKey_unchanged {K V : Type} (x : K) (ls : List (K × V)) :
    adelKey x ls = ls ↔ x ∉ ls.map Prod.fst := by
  classical
  constructor
  · intro h mem
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp mem
    have hmem : p ∈ adelKey x ls := by rw [h]; exact hp
    obtain ⟨k1, v⟩ := p
    simp only [Prod.fst_mk] at hfst
    have hk := (mem_adelKey ls k1 v x).mp (by simpa using hmem)
    exact hk.1 hfst
  · intro hnot
    induction ls with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      have ha : a ≠ x := by
        intro h
        exact hnot (by simp [h])
      have hrest : x ∉ rest.map Prod.fst := by
        intro h
        exact hnot (by simp [h])
      simp [adelKey, ha, ih hrest]

open Classical in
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
      simp [afUpdKey, adelKey, hx, hy]
    · by_cases hy : a = y
      · simp [afUpdKey, adelKey, hx, hy]
      · simp [afUpdKey, adelKey, hx, hy, ih]

end Flapjack
