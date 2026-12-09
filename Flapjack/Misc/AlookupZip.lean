module

public import Flapjack.FiniteMap.AlistExact.Lookup
public import Flapjack.Misc.Option
public import Mathlib.Data.Set.Basic

@[expose] public section

/-! HOL `ALL_DISTINCT_PERM_ALOOKUP_ZIP`: with distinct keys, permuting the key
list re-pairs every entry of `l₁` with the value looked up in `l₁ ++ l₃`. -/
namespace Flapjack

/-- Membership in `zip l (l.map f)` exposes the common index and the image. -/
private theorem mem_zip_self_image {α β : Type} (l : List α) (f : α → β) (x : α) (y : β)
    (hx : x ∈ l) (hfx : f x = y) : (x, y) ∈ List.zip l (l.map f) := by
  obtain ⟨n, hn, hln⟩ := List.mem_iff_getElem.mp hx
  refine List.mem_iff_getElem.mpr ⟨n, ?_, ?_⟩
  · simpa [List.length_zip] using hn
  · simp [hln, hfx]

/-- Original `ALL_DISTINCT_PERM_ALOOKUP_ZIP` (`cakeml/misc/miscScript.sml:1318`):
distinct keys and a permutation of the key list re-pair the entries of `l₁` with
their values looked up in `l₁ ++ l₃`. HOL's `THE o ALOOKUP` is `holThe` applied
to `holALookup`; its `Nonempty` instance is the inhabitedness every HOL type has. -/
@[hol "cakeml/misc/miscScript.sml" "ALL_DISTINCT_PERM_ALOOKUP_ZIP"
  (total_function_inhabitants := [β])]
theorem allDistinctPermAlookupZip {α β : Type} [Nonempty β]
    (l₁ : List (α × β)) (l₂ : List α) (l₃ : List (α × β))
    (h : (l₁.map Prod.fst).Nodup ∧ List.Perm (l₁.map Prod.fst) l₂) :
    {p | p ∈ l₁} =
      {p | p ∈ List.zip l₂ (l₂.map fun x => holThe (holALookup (l₁ ++ l₃) x))} := by
  classical
  ext p
  obtain ⟨x, y⟩ := p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hmem
    have hx : x ∈ l₂ := by
      have hxkeys : x ∈ l₁.map Prod.fst := List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
      exact (List.Perm.mem_iff h.2).mp hxkeys
    have hlookup₁ : holALookup l₁ x = some y :=
      holALookup_of_distinct_member l₁ x y ⟨h.1, hmem⟩
    have hlookup : holALookup (l₁ ++ l₃) x = some y := by
      rw [holALookup_append, hlookup₁]
    have hfx : holThe (holALookup (l₁ ++ l₃) x) = y := by
      rw [hlookup]
      simp [holThe]
    exact mem_zip_self_image l₂ (fun z => holThe (holALookup (l₁ ++ l₃) z)) x y hx hfx
  · intro hmem
    obtain ⟨n, hn, hpair⟩ := List.mem_iff_getElem.mp hmem
    rw [List.getElem_zip, List.getElem_map] at hpair
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxn, hfn⟩ := hpair
    have hxmem : x ∈ l₂ := by
      refine List.mem_iff_getElem.mpr ⟨n, ?_, hxn⟩
      exact List.lt_length_left_of_zip hn
    have hxkeys : x ∈ l₁.map Prod.fst := (List.Perm.mem_iff h.2).mpr hxmem
    obtain ⟨⟨b, c⟩, hmeml, hbc⟩ := List.mem_map.mp hxkeys
    have hb : b = x := hbc
    subst b
    have hlookup₁ : holALookup l₁ x = some c :=
      holALookup_of_distinct_member l₁ x c ⟨h.1, hmeml⟩
    have hlookup : holALookup (l₁ ++ l₃) x = some c := by
      rw [holALookup_append, hlookup₁]
    have hfx : holThe (holALookup (l₁ ++ l₃) x) = y := by
      rw [← hxn]
      exact hfn
    rw [hlookup] at hfx
    simp [holThe] at hfx
    rw [hfx] at hmeml
    exact hmeml

end Flapjack
