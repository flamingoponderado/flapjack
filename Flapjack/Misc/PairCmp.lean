module

public import Flapjack.FiniteMap.Toto

@[expose] public section

/-!
# HOL `pair_cmp`

Counterpart of `pair_cmp_def` (`HOL/src/finite_maps/comparisonScript.sml:59`,
the `pair_compare_def` instance) and `TotOrd_pair_cmp`
(`cakeml/misc/miscScript.sml:4473-4478`). HOL renders `ordering` as Lean's core
`Ordering` (`.lt`/`.eq`/`.gt`), as in `Flapjack/Misc/SumCmp.lean`.
-/

namespace Flapjack

/-- Exact HOL `pair_cmp_def`: compare the first components and fall through to
    the second comparison only on equality, otherwise return the first result.
    The typed capture shows four independent type variables (`c1 : α → β →
    ordering`, `c2 : γ → δ → ordering`, `x : α # γ`, `y : β # δ`).  HOL's
    `case c1 a x of EQUAL => c2 b y | res => res` is the same function as the
    `if` written here. -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "pair_cmp_def"]
def pairCmp {α β γ δ : Type} (c1 : α → β → Ordering) (c2 : γ → δ → Ordering)
    (first : α × γ) (second : β × δ) : Ordering :=
  if c1 first.1 second.1 = .eq then c2 first.2 second.2 else c1 first.1 second.1

/-- Original `TotOrd_pair_cmp`: the lexicographic pair comparator built from two
    total orders is a total order.  HOL derives this in one line through
    `pair_cmp_lexTO` and `TO_lexTO`; this proof splits on the component
    comparisons instead, so it is longer than the 5-line HOL script.  The
    multiple is disclosed beside the declaration and in the manifest note. -/
@[hol "cakeml/misc/miscScript.sml" "TotOrd_pair_cmp"]
theorem totOrd_pairCmp {α β : Type} (c1 : α → α → Ordering) (c2 : β → β → Ordering)
    (h : Flapjack.FiniteMap.Toto.totOrd c1 ∧ Flapjack.FiniteMap.Toto.totOrd c2) :
    Flapjack.FiniteMap.Toto.totOrd (pairCmp c1 c2) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1eq, h1gt, h1tr⟩ := h1
  obtain ⟨h2eq, h2gt, h2tr⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    obtain ⟨a, b⟩ := p
    obtain ⟨x, y⟩ := q
    by_cases hc : c1 a x = .eq
    · have hax : a = x := (h1eq a x).mp hc
      subst hax
      simp [pairCmp, hc, h2eq b y, Prod.ext_iff]
    · have hne : a ≠ x := fun h => hc ((h1eq a x).mpr h)
      simp [pairCmp, hc, hne, Prod.ext_iff]
  · intro p q
    obtain ⟨a, b⟩ := p
    obtain ⟨x, y⟩ := q
    by_cases hc : c1 a x = .eq
    · have hax : a = x := (h1eq a x).mp hc
      subst hax
      simp [pairCmp, hc, h2gt b y]
    · have hxne : c1 x a ≠ .eq := by
        intro h
        exact hc ((h1eq a x).mpr ((h1eq x a).mp h).symm)
      by_cases hlt : c1 a x = .lt
      · have hxgt : c1 x a = .gt := by
          have hnotlt : c1 x a ≠ .lt := by
            intro h
            have hgt : c1 a x = .gt := (h1gt a x).mpr h
            rw [hlt] at hgt
            simp at hgt
          cases h : c1 x a
          · exact absurd h hnotlt
          · exact absurd h hxne
          · rfl
        simp [pairCmp, hlt, hxgt]
      · have hgt : c1 a x = .gt := by
          cases h : c1 a x
          all_goals simp_all
        have hxlt : c1 x a = .lt := (h1gt a x).mp hgt
        simp [pairCmp, hgt, hxlt]
  · intro p q r hpq
    obtain ⟨hlt1, hlt3⟩ := hpq
    obtain ⟨a, b⟩ := p
    obtain ⟨x, y⟩ := q
    obtain ⟨u, v⟩ := r
    by_cases hc : c1 a x = .eq
    · by_cases hd : c1 x u = .eq
      · have hax : a = x := (h1eq a x).mp hc
        have hxu : x = u := (h1eq x u).mp hd
        have hau : a = u := hax.trans hxu
        have he : c1 a u = .eq := by
          rw [hau]
          exact (h1eq u u).mpr rfl
        have hlt1' : c2 b y = .lt := by
          simp only [pairCmp, hc, ite_true] at hlt1
          exact hlt1
        have hlt3' : c2 y v = .lt := by
          simp only [pairCmp, hd, ite_true] at hlt3
          exact hlt3
        simp only [pairCmp, he, ite_true]
        exact h2tr b y v ⟨hlt1', hlt3'⟩
      · have hax : a = x := (h1eq a x).mp hc
        have hlt : c1 x u = .lt := by
          simp only [pairCmp, hd, ite_false] at hlt3
          exact hlt3
        have hau : c1 a u = .lt := by
          rw [hax]
          exact hlt
        have hne : c1 a u ≠ .eq := by
          rw [hau]
          simp
        simp only [pairCmp, hne, ite_false]
        exact hau
    · have hlt : c1 a x = .lt := by
        simp only [pairCmp, hc, ite_false] at hlt1
        exact hlt1
      by_cases hd : c1 x u = .eq
      · have hxu : x = u := (h1eq x u).mp hd
        have hau : c1 a u = .lt := by
          rw [← hxu]
          exact hlt
        have hne : c1 a u ≠ .eq := by
          rw [hau]
          simp
        simp only [pairCmp, hne, ite_false]
        exact hau
      · have hlt' : c1 x u = .lt := by
          simp only [pairCmp, hd, ite_false] at hlt3
          exact hlt3
        have hau : c1 a u = .lt := h1tr a x u ⟨hlt, hlt'⟩
        have hne : c1 a u ≠ .eq := by
          rw [hau]
          simp
        simp only [pairCmp, hne, ite_false]
        exact hau

end Flapjack
