module

public import Flapjack.Misc.BalancedMap.CompareSubmap
public import Flapjack.FiniteMap.Comparison.OrderTheorems
public import Flapjack.Misc.Sorting
public import Flapjack.Misc.ListEl
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Balanced-map comparison setup

Ports `compare_good_cmp` and the local lemmas `NONE_lem`, `pair_cmp_lem` and
`EXT2` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:3232-3330`.
-/

namespace Flapjack.Misc.BalancedMap

open FiniteMap.Comparison
open Flapjack.Basis.Pure.MlList

/-- HOL `NONE_lem`: an optional value is `NONE` exactly when it is not `SOME`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "NONE_lem"]
theorem noneLem {α : Type} (x : Option α) :
    x = none ↔ ¬ ∃ y : α, x = some y := by
  cases x with
  | none => simp
  | some y => simp

/-- HOL `pair_cmp_lem`: the pair comparator is `Equal` exactly when both
component comparisons are `Equal`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "pair_cmp_lem"]
theorem pairCmpLem {α β γ δ : Type} (cmp1 : α → β → Ordering)
    (cmp2 : γ → δ → Ordering) (x1 : α) (x2 : γ) (y1 : β) (y2 : δ) :
    pairCmp cmp1 cmp2 (x1, x2) (y1, y2) = .eq ↔
      cmp1 x1 y1 = .eq ∧ cmp2 x2 y2 = .eq := by
  unfold pairCmp
  by_cases h : cmp1 x1 y1 = .eq
  · simp [h]
  · simp [h]

/-- HOL `EXT2`: two sets of pairs are equal exactly when they have the same
members at every key-value pair. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "EXT2"]
theorem ext2 {α β : Type} (s1 s2 : Set (α × β)) :
    s1 = s2 ↔ ∀ (k : α) (v : β), (k, v) ∈ s1 ↔ (k, v) ∈ s2 := by
  constructor
  · intro h k v
    rw [h]
  · intro h
    ext p
    obtain ⟨k, v⟩ := p
    exact h k v

/-- HOL `compare_good_cmp`: the map comparator formed from two good key and
value comparators is good.  Length note: HOL is 15 lines (3232-3246); Lean is
60 lines (about 4x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_good_cmp"]
theorem compareGoodCmp {α β : Type} (cmp1 : α → α → Ordering)
    (cmp2 : β → β → Ordering) (h : goodCmp cmp1 ∧ goodCmp cmp2) :
    goodCmp (compare cmp1 cmp2) := by
  have hpair : goodCmp (pairCmp cmp1 cmp2) := pairCmpGood cmp1 cmp2 h
  have hlist : goodCmp (listCompare (pairCmp cmp1 cmp2)) :=
    listCmpGood (pairCmp cmp1 cmp2) hpair
  rcases hlist with ⟨hrefl, hsym, hswap, heqLt, hltEq, heqEq, hltLt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simpa only [compare] using hrefl (toAscList t)
  · intro t1 t2 h12
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .eq := by
      simpa only [compare] using h12
    simpa only [compare] using hsym (toAscList t1) (toAscList t2) h12'
  · intro t1 t2
    simpa only [compare] using hswap (toAscList t1) (toAscList t2)
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .eq := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .lt := by
      simpa only [compare] using h23
    simpa only [compare] using
      heqLt (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .lt := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .eq := by
      simpa only [compare] using h23
    simpa only [compare] using
      hltEq (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .eq := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .eq := by
      simpa only [compare] using h23
    simpa only [compare] using
      heqEq (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .lt := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .lt := by
      simpa only [compare] using h23
    simpa only [compare] using
      hltLt (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩

/-- HOL `strict_sorted_unique`: in a strictly sorted list of pairs, two
members whose keys are comparator-equivalent are the same pair.  Length note:
HOL is 17 lines (3317-3333); Lean is 46 lines (about 2.7x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "strict_sorted_unique"]
theorem strictSortedUnique {α β : Type} (cmp : α → α → Ordering)
    (l : List (α × β)) (x1 : α) (y1 : β) (x2 : α) (y2 : β) :
    goodCmp cmp ∧
      holSorted (fun (p q : α × β) => cmp p.1 q.1 = .lt) l ∧
      (x1, y1) ∈ l ∧ (x2, y2) ∈ l ∧ cmp x1 x2 = .eq →
    x1 = x2 ∧ y1 = y2 := by
  revert x1 y1 x2 y2
  induction l with
  | nil =>
    intro x1 y1 x2 y2 h
    rcases h with ⟨_, _, hm1, _, _⟩
    simp at hm1
  | cons head rest ih =>
    intro x1 y1 x2 y2 h
    rcases h with ⟨hgood, hsorted, hm1, hm2, heq⟩
    obtain ⟨k, v⟩ := head
    have hltLt := hgood.2.2.2.2.2.2
    have hsym := hgood.2.1
    have htrans : holTransitive (fun (p q : α × β) => cmp p.1 q.1 = .lt) := by
      intro p q r hpq
      exact hltLt p.1 q.1 r.1 hpq
    have hparts := (holSortedEq (fun (p q : α × β) => cmp p.1 q.1 = .lt)
      rest (k, v) htrans).mp hsorted
    have hhead : ∀ q, q ∈ rest → cmp k q.1 = .lt := by
      intro q hq
      exact hparts.2 q hq
    simp only [List.mem_cons, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨hx1, hy1⟩ | hp
    · rcases hm2 with ⟨hx2, hy2⟩ | hq
      · exact ⟨hx1.trans hx2.symm, hy1.trans hy2.symm⟩
      · have hR : cmp k x2 = .lt := hhead (x2, y2) hq
        have hEq' : cmp k x2 = .eq := by
          rw [hx1] at heq
          exact heq
        cases hR.symm.trans hEq'
    · rcases hm2 with ⟨hx2, hy2⟩ | hq
      · have hR : cmp k x1 = .lt := hhead (x1, y1) hp
        have hEq' : cmp k x1 = .eq := by
          have hk : cmp x1 k = .eq := by
            rw [hx2] at heq
            exact heq
          exact hsym x1 k hk
        cases hR.symm.trans hEq'
      · exact ih x1 y1 x2 y2 ⟨hgood, hparts.1, hp, hq, heq⟩

/-- HOL `strict_sorted_eq_el`: equal keys of the elements at two positions in a
strictly sorted list force the positions to be equal.  Length note: HOL is 34
lines (3335-3368); Lean is 34 lines (about 1.0x, under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "strict_sorted_eq_el"
  (total_function_inhabitants := [α, β])]
theorem strictSortedEqEl {α β : Type} [Nonempty α] [Nonempty β]
    (cmp : α → α → Ordering) (l : List (α × β)) (m n : Nat) :
    goodCmp cmp ∧
      holSorted (fun (p q : α × β) => cmp p.1 q.1 = .lt) l ∧
      cmp (holEl m l).1 (holEl n l).1 = .eq ∧
      m < l.length ∧ n < l.length →
    m = n := by
  intro h
  rcases h with ⟨hgood, hsorted, heq, hm, hn⟩
  have hRtrans : holTransitive (fun (p q : α × β) => cmp p.1 q.1 = .lt) := by
    intro p q r hpq
    exact hgood.2.2.2.2.2.2 p.1 q.1 r.1 hpq
  have hRirrefl : holIrreflexive (fun (p q : α × β) => cmp p.1 q.1 = .lt) := by
    intro p hlt
    have hEq : cmp p.1 p.1 = .eq := hgood.1 p.1
    cases hEq.symm.trans hlt
  have hnodup : l.Nodup :=
    holSorted_all_distinct l _ ⟨hRirrefl, hRtrans⟩ hsorted
  have hmemM : holEl m l ∈ l := by
    rw [holEl_eq_getElem m l hm]
    exact List.getElem_mem _
  have hmemN : holEl n l ∈ l := by
    rw [holEl_eq_getElem n l hn]
    exact List.getElem_mem _
  have hpairs := strictSortedUnique cmp l (holEl m l).1 (holEl m l).2
    (holEl n l).1 (holEl n l).2 ⟨hgood, hsorted, hmemM, hmemN, heq⟩
  have hEqPair : holEl m l = holEl n l := Prod.ext hpairs.1 hpairs.2
  have hget : l[m]'hm = l[n]'hn := by
    rw [← holEl_eq_getElem m l hm, ← holEl_eq_getElem n l hn, hEqPair]
  exact (@List.Nodup.getElem_inj_iff _ _ hnodup m hm n hn).mp hget

end Flapjack.Misc.BalancedMap
