module

public import Flapjack.Misc.Sptree.DomainFinite
public import Flapjack.Misc.Sptree.ToList
public import Flapjack.Misc.Permutes

@[expose] public section

/-!
# `tlookup` is a bijection when the tree's values are its keys

Counterpart of `cakeml/misc/miscScript.sml`'s `tlookup_bij_suff`: if the values
stored in the tree are exactly its key domain, then `tlookup` is a bijection of
the whole universe. The proof follows the source: the domain is finite
(`sptDomain_finite`), the image of the domain under `tlookup` is the domain
itself, and `CARD_IMAGE_ID_BIJ` (`cardImageIdBij`) upgrades that to a bijection
on the domain; `tlookup` is the identity off the domain, so it extends to
`UNIV` (the source's `BIJ_support`).
-/

namespace Flapjack

/-- A defined key maps to its stored value. -/
private theorem tlookup_of_some {names : Spt Nat} {k v : Nat}
    (h : sptLookup k names = some v) : tlookup names k = v := by
  simp [tlookup, h]

/-- Original `tlookup_bij_suff`: when the tree's values are its key domain,
`tlookup` is a bijection of `UNIV`. -/
@[hol "cakeml/misc/miscScript.sml" "tlookup_bij_suff"]
theorem tlookup_bij_suff (names : Spt Nat)
    (h : (fun v => v ∈ sptToList names) = sptDomain names) :
    holBij (tlookup names) (fun _ => True) (fun _ => True) := by
  classical
  set s : Set Nat := Set.ofPred (sptDomain names) with hs
  have hpoint : ∀ v, (v ∈ sptToList names) ↔ v ∈ s := by
    intro v
    exact Iff.of_eq (congrFun h v)
  have hfin : s.Finite := sptDomain_finite names
  have himage : tlookup names '' s = s := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨v, hv⟩ := (sptDomain_iff_lookup names x).1 hx
      have hmem : v ∈ sptToList names := (sptMemToList v names).2 ⟨x, hv⟩
      simpa [tlookup_of_some hv] using (hpoint v).1 hmem
    · intro y hy
      have hmem : y ∈ sptToList names := (hpoint y).2 hy
      obtain ⟨k, hk⟩ := (sptMemToList y names).1 hmem
      refine ⟨k, (sptDomain_iff_lookup names k).2 ⟨y, hk⟩, tlookup_of_some hk⟩
  have hcard : (tlookup names '' s).ncard = s.ncard := by rw [himage]
  have hmap : ∀ x ∈ s, tlookup names x ∈ s := by
    intro x hx
    rw [← himage]
    exact ⟨x, hx, rfl⟩
  have hperm : holPermutes (tlookup names) s :=
    cardImageIdBij s (tlookup names) hfin ⟨hmap, hcard⟩
  unfold holPermutes at hperm
  unfold holBij holInj holSurj at hperm ⊢
  obtain ⟨⟨-, hinjS⟩, ⟨-, hsurjS⟩⟩ := hperm
  refine ⟨⟨fun _ _ => trivial, ?_⟩, ⟨fun _ _ => trivial, ?_⟩⟩
  · intro x y _ heq
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · exact hinjS x y ⟨hx, hy⟩ heq
      · have hyid : tlookup names y = y := tlookup_id y names hy
        have hfx : tlookup names x ∈ s := hmap x hx
        have : y ∈ s := by
          rw [← hyid, ← heq]
          exact hfx
        exact absurd this hy
    · have hxid : tlookup names x = x := tlookup_id x names hx
      by_cases hy : y ∈ s
      · have hfy : tlookup names y ∈ s := hmap y hy
        have : x ∈ s := by
          rw [← hxid, heq]
          exact hfy
        exact absurd this hx
      · have hyid : tlookup names y = y := tlookup_id y names hy
        rw [hxid, hyid] at heq
        exact heq
  · intro y _
    by_cases hy : y ∈ s
    · obtain ⟨x, hx, hxy⟩ := hsurjS y hy
      exact ⟨x, trivial, hxy⟩
    · exact ⟨y, trivial, tlookup_id y names hy⟩

/-- Original `tlookup_bij_iff`: `tlookup` is a bijection of `UNIV` exactly when
the tree's values are its key domain. -/
@[hol "cakeml/misc/miscScript.sml" "tlookup_bij_iff"]
theorem tlookup_bij_iff (names : Spt Nat) :
    holBij (tlookup names) (fun _ => True) (fun _ => True) ↔
      (fun v => v ∈ sptToList names) = sptDomain names := by
  constructor
  · intro hbij
    unfold holBij holInj holSurj at hbij
    obtain ⟨⟨-, hinj⟩, ⟨-, hsurj⟩⟩ := hbij
    have hpoint : ∀ v, (v ∈ sptToList names) ↔ sptDomain names v := by
      intro v
      constructor
      · intro hmem
        obtain ⟨k, hk⟩ := (sptMemToList v names).1 hmem
        by_cases hkv : k = v
        · have hv : sptLookup v names = some v := hkv ▸ hk
          exact (sptDomain_iff_lookup names v).2 ⟨v, hv⟩
        · by_contra hnot
          have hvid : tlookup names v = v := tlookup_id v names hnot
          have hk' : tlookup names k = v := tlookup_of_some hk
          have : k = v := hinj k v ⟨trivial, trivial⟩ (by rw [hk', hvid])
          exact hkv this
      · intro hdom
        obtain ⟨w, hw⟩ := (sptDomain_iff_lookup names v).1 hdom
        by_contra hnot
        have hnone : ∀ k, sptLookup k names ≠ some v := by
          intro k hk
          exact hnot ((sptMemToList v names).2 ⟨k, hk⟩)
        obtain ⟨g, _, hg⟩ := hsurj v trivial
        cases hl : sptLookup g names with
        | none =>
          have : g = v := by
            simpa [tlookup, hl] using hg
          rw [this] at hl
          rw [hl] at hw
          exact absurd hw.symm (by simp)
        | some x =>
          have hx : x = v := by
            simpa [tlookup, hl] using hg
          exact hnone g (by rw [hl, hx])
    funext v
    exact propext (hpoint v)
  · intro h
    exact tlookup_bij_suff names h

end Flapjack
