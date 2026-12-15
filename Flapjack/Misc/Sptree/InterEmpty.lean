module

public import Flapjack.Misc.Sptree.Wf

@[expose] public section

/-!
# HOL `inter_union_empty` and `inter_insert_empty`

Counterparts of `cakeml/misc/miscScript.sml`'s `inter_union_empty` and
`inter_insert_empty`, over the reviewed `sptInter`/`sptUnion`/`sptInsert` and
the exact `Spt` carrier.  HOL's `isEmpty t` is the overload `\t. t = LN`, so it
is rendered as `t = .ln`; `n ∉ domain t2` is `¬ sptMem n t2` (the characteristic
domain predicate) and `insert n () t1` inserts the unit payload `()`.
-/

namespace Flapjack

/-- Original `inter_union_empty`: intersecting a union with `c` is empty exactly
when both component intersections with `c` are empty. -/
@[hol "cakeml/misc/miscScript.sml" "inter_union_empty"]
theorem interUnionEmpty {α β : Type} (a : Spt α) (b : Spt α) (c : Spt β) :
    sptInter (sptUnion a b) c = .ln ↔ sptInter a c = .ln ∧ sptInter b c = .ln := by
  have hInter : ∀ (k : Nat) (X : Spt α) (Y : Spt β),
      sptLookup k (sptInter X Y) = none ↔
        ¬(sptLookup k X ≠ none ∧ sptLookup k Y ≠ none) := by
    intro k X Y
    rw [sptLookup_sptInterCases]
    cases sptLookup k X
    all_goals cases sptLookup k Y
    all_goals simp
  have hUnion : ∀ (k : Nat),
      sptLookup k (sptUnion a b) ≠ none ↔
        (sptLookup k a ≠ none ∨ sptLookup k b ≠ none) := by
    intro k
    rw [sptLookup_sptUnion]
    cases sptLookup k a
    all_goals simp
  rw [sptWfDomainEmpty _ (sptWfInter (sptUnion a b) c),
    sptWfDomainEmpty _ (sptWfInter a c),
    sptWfDomainEmpty _ (sptWfInter b c)]
  simp only [sptDomain_eq_false]
  simp only [hInter, hUnion]
  constructor
  · intro h
    constructor
    · intro k hk
      exact h k ⟨Or.inl hk.1, hk.2⟩
    · intro k hk
      exact h k ⟨Or.inr hk.1, hk.2⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases hk.1 with ha | hb
    · exact h1 k ⟨ha, hk.2⟩
    · exact h2 k ⟨hb, hk.2⟩

/-- Original `inter_insert_empty`: if inserting `n` into `t1` and intersecting
with `t2` is empty, then `n` is not in `t2`'s domain and `t1 ∩ t2` is empty. -/
@[hol "cakeml/misc/miscScript.sml" "inter_insert_empty"]
theorem interInsertEmpty {β : Type} (n : Nat) (t1 : Spt Unit) (t2 : Spt β) :
    sptInter (sptInsert n () t1) t2 = .ln →
      ¬ sptMem n t2 ∧ sptInter t1 t2 = .ln := by
  intro h
  have hall : ∀ k, sptLookup k (sptInter (sptInsert n () t1) t2) = none := by
    have hd := (sptWfDomainEmpty _ (sptWfInter (sptInsert n () t1) t2)).mp h
    exact (sptDomain_eq_false _).mp hd
  have hInterN : ∀ (k : Nat),
      sptLookup k (sptInter (sptInsert n () t1) t2) = none ↔
        ¬(sptLookup k (sptInsert n () t1) ≠ none ∧ sptLookup k t2 ≠ none) := by
    intro k
    rw [sptLookup_sptInterCases]
    cases sptLookup k (sptInsert n () t1)
    all_goals cases sptLookup k t2
    all_goals simp
  have hn : sptLookup n t2 = none := by
    have hk := (hInterN n).mp (hall n)
    rw [sptLookup_sptInsert_same] at hk
    simpa using hk
  constructor
  · intro hmem
    rw [sptMem_iff_lookup] at hmem
    obtain ⟨v, hv⟩ := hmem
    rw [hn] at hv
    simp at hv
  · have hdom : sptDomain (sptInter t1 t2) = fun _ => False := by
      rw [sptDomain_eq_false]
      intro k
      have hk := (hInterN k).mp (hall k)
      rw [sptLookup_sptInterCases]
      by_cases hkn : k = n
      · rw [hkn]
        rw [hn]
        cases sptLookup n t1
        all_goals simp
      · rw [sptLookup_sptInsert_ne n k () t1 hkn] at hk
        cases ha : sptLookup k t1 with
        | none => simp
        | some a =>
          cases hb : sptLookup k t2 with
          | none => simp
          | some b =>
            exact False.elim (hk ⟨by simp [ha], by simp [hb]⟩)
    exact (sptWfDomainEmpty _ (sptWfInter t1 t2)).mpr hdom

end Flapjack
