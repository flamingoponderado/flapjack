module

public import Flapjack.Misc.BalancedMap.CompareSubmap
public import Flapjack.Misc.BalancedMap.FoldCorrect
public import Flapjack.Misc.BalancedMap.PrelimCorrect
public import Flapjack.FiniteMap.Comparison.OrderTheorems
public import Flapjack.FiniteMap.Exact.Relation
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

private theorem pairCmpEqComponents {α β γ δ : Type}
    (cmp1 : α → β → Ordering) (cmp2 : γ → δ → Ordering)
    (p : α × γ) (q : β × δ) :
    pairCmp cmp1 cmp2 p q = .eq ↔
      cmp1 p.1 q.1 = .eq ∧ cmp2 p.2 q.2 = .eq := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      exact pairCmpLem cmp1 cmp2 p1 p2 q1 q2

private theorem pairCmpEqSymm {α β : Type}
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (hgood : goodCmp cmp1 ∧ goodCmp cmp2) {p q : α × β}
    (h : pairCmp cmp1 cmp2 p q = .eq) :
    pairCmp cmp1 cmp2 q p = .eq := by
  rw [pairCmpEqComponents] at h ⊢
  exact ⟨hgood.1.2.1 p.1 q.1 h.1, hgood.2.2.1 p.2 q.2 h.2⟩

private theorem forall₂_pairCmp_eq_symm {α β : Type}
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (hgood : goodCmp cmp1 ∧ goodCmp cmp2) :
    ∀ {l1 l2 : List (α × β)},
      List.Forall₂ (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq) l1 l2 →
      List.Forall₂ (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq) l2 l1 := by
  intro l1 l2 h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hp htail ih =>
      exact List.Forall₂.cons (pairCmpEqSymm cmp1 cmp2 hgood hp) ih

private theorem forall₂_pairCmp_liftKey_values {α β : Type}
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (hgood : goodCmp cmp1 ∧ goodCmp cmp2) :
    ∀ (l1 l2 : List (α × β)),
      List.Forall₂ (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq) l1 l2 →
      ∀ (k : Set α) (v1 : β),
        (k, v1) ∈ liftKey cmp1 {p : α × β | p ∈ l1} →
        ∃ v2 : β, (k, v2) ∈ liftKey cmp1 {p : α × β | p ∈ l2} ∧
          cmp2 v1 v2 = .eq := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hrel k v1 hmem
    cases hrel with
    | nil =>
      rcases (Set.mem_image _ _ _).mp hmem with ⟨p, hp, _⟩
      simp only [Set.mem_ofPred_eq] at hp
      cases hp
  | cons p rest ih =>
    intro l2 hrel k v1 hmem
    cases l2 with
    | nil => cases hrel
    | cons q rest2 =>
      cases hrel with
      | cons hp htail =>
        rcases (Set.mem_image _ _ _).mp hmem with ⟨r, hr, hpair⟩
        simp only [Set.mem_ofPred_eq, List.mem_cons] at hr
        rcases hr with hrHead | hrTail
        · subst r
          rcases (pairCmpEqComponents cmp1 cmp2 p q).mp hp with ⟨hcmp1, hcmp2⟩
          have hkey : keySet cmp1 p.1 = k := by
            have := congrArg Prod.fst hpair
            simpa using this
          have hval : p.2 = v1 := by
            have := congrArg Prod.snd hpair
            simpa using this
          have hqkey : keySet cmp1 q.1 = k := by
            have hsym := hgood.1.2.1 p.1 q.1 hcmp1
            have heq := (keySetEq cmp1 q.1 p.1 hgood.1).mpr hsym
            exact heq.trans hkey
          refine ⟨q.2, ?_, ?_⟩
          · simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq]
            exact ⟨q, List.mem_cons_self, Prod.ext hqkey rfl⟩
          · rw [← hval]
            exact hcmp2
        · have hmemTail : (k, v1) ∈ liftKey cmp1 {p : α × β | p ∈ rest} := by
            simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq]
            exact ⟨r, hrTail, hpair⟩
          rcases ih rest2 htail k v1 hmemTail with ⟨v2, hv2, hval2⟩
          refine ⟨v2, ?_, hval2⟩
          simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq] at hv2 ⊢
          rcases hv2 with ⟨s, hs, hsPair⟩
          have hs' : s ∈ q :: rest2 := by
            simp only [List.mem_cons]
            exact Or.inr hs
          exact ⟨s, hs', hsPair⟩

private theorem forall₂_take_getElem {α β : Type} {R : α → β → Prop}
    {l1 : List α} {l2 : List β} {n i : Nat}
    (hn1 : n ≤ l1.length) (hn2 : n ≤ l2.length)
    (htake : List.Forall₂ R (l1.take n) (l2.take n)) (hi : i < n) :
    R (l1[i]'(by omega)) (l2[i]'(by omega)) := by
  have hlen1 : (l1.take n).length = n := List.length_take_of_le hn1
  have hlen2 : (l2.take n).length = n := List.length_take_of_le hn2
  have hget := htake.get (i := i) (by omega) (by omega)
  simpa only [List.get_eq_getElem, List.getElem_take] using hget

private theorem sorted_key_lt {α β : Type} (cmp : α → α → Ordering)
    (hgood : goodCmp cmp) {l : List (α × β)}
    (hsorted : Flapjack.holSorted (fun p q : α × β => cmp p.1 q.1 = .lt) l)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    cmp (l[i]).1 (l[j]).1 = .lt := by
  have htrans : Flapjack.holTransitive
      (fun p q : α × β => cmp p.1 q.1 = .lt) := by
    intro p q r hpq
    exact hgood.2.2.2.2.2.2 p.1 q.1 r.1 hpq
  have hp := Flapjack.pairwise_of_holSorted _ htrans l hsorted
  exact hp.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij

private theorem exists_toAscList_entry_of_lookup {κ ν : Type}
    (cmp : κ → κ → Ordering) (t : Map κ ν)
    (hprem : goodCmp cmp ∧ invariant cmp t)
    (k : Set κ) (v : ν) (hlook : (toFmap cmp t).lookup k = some v) :
    ∃ p ∈ toAscList t, keySet cmp p.1 = k ∧ p.2 = v := by
  have hspec := toAscListThm cmp t hprem
  have hmemList : (k, v) ∈ Flapjack.fmapToAlist (toFmap cmp t) :=
    (mem_fmapToAlist _ _).mpr hlook
  have hmemSet : (k, v) ∈
      {p | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} := hmemList
  rw [← hspec.2] at hmemSet
  rcases (Set.mem_image _ _ _).mp hmemSet with ⟨⟨p, w⟩, hp, hpair⟩
  simp only [Set.mem_ofPred_eq] at hp
  simp only [Prod.mk.injEq] at hpair
  exact ⟨(p, w), hp, hpair.1, hpair.2⟩

private theorem not_mem_toAscList_of_lookup_none {κ ν : Type}
    (cmp : κ → κ → Ordering) (t : Map κ ν)
    (hprem : goodCmp cmp ∧ invariant cmp t)
    (k : Set κ) (hlook : (toFmap cmp t).lookup k = none) :
    ∀ (key : κ) (val : ν), k ≠ keySet cmp key ∨ (key, val) ∉ toAscList t := by
  intro key val
  by_cases hk : k = keySet cmp key
  · right
    intro hmem
    have hsome := mem_toAscList cmp t key val ⟨hprem.1, hprem.2, hmem⟩
    rw [← hk] at hsome
    rw [hlook] at hsome
    cases hsome
  · exact Or.inl hk

private theorem keyClassWitness_of_left_mem {α β : Type}
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (hgood1 : goodCmp cmp1) {l1 l2 : List (α × β)}
    (hsorted1 : Flapjack.holSorted
      (fun p q : α × β => cmp1 p.1 q.1 = .lt) l1)
    {k : Set α}
    (hP : (∀ (y : β) (p1' : α) (y' : β) (p1'' : α),
        (k ≠ keySet cmp1 p1' ∨ ¬ ((p1', y) ∈ l1)) ∧
        (k ≠ keySet cmp1 p1'' ∨ ¬ ((p1'', y') ∈ l2))) ∨
      ∃ (x : β) (y : β) (p1' : α) (p1'' : α),
        (k = keySet cmp1 p1' ∧ (p1', x) ∈ l1) ∧
        (k = keySet cmp1 p1'' ∧ (p1'', y) ∈ l2) ∧
        cmp2 x y = .eq)
    {p : α × β} (hp : p ∈ l1) (hk : k = keySet cmp1 p.1) :
    ∃ (pb : α) (y : β), k = keySet cmp1 pb ∧ (pb, y) ∈ l2 ∧
      cmp2 p.2 y = .eq := by
  rcases hP with hnone | ⟨x, y, pa, pb, hpa, hpb, hval⟩
  · exfalso
    have hc := hnone p.2 p.1 p.2 p.1
    rcases hc.1 with hne | hnot
    · exact hne hk
    · exact hnot hp
  · rcases hpa with ⟨hka, hmemA⟩
    rcases hpb with ⟨hkb, hmemB⟩
    have hcmp : cmp1 p.1 pa = .eq := by
      have hset : keySet cmp1 p.1 = keySet cmp1 pa := hk.symm.trans hka
      exact (keySetEq cmp1 p.1 pa hgood1).mp hset
    have huniq := strictSortedUnique cmp1 l1 p.1 p.2 pa x
      ⟨hgood1, hsorted1, hp, hmemA, hcmp⟩
    refine ⟨pb, y, hkb, hmemB, ?_⟩
    rw [huniq.2]
    exact hval

private theorem keyClassWitness_of_right_mem {α β : Type}
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (hgood1 : goodCmp cmp1) {l1 l2 : List (α × β)}
    (hsorted2 : Flapjack.holSorted
      (fun p q : α × β => cmp1 p.1 q.1 = .lt) l2)
    {k : Set α}
    (hP : (∀ (y : β) (p1' : α) (y' : β) (p1'' : α),
        (k ≠ keySet cmp1 p1' ∨ ¬ ((p1', y) ∈ l1)) ∧
        (k ≠ keySet cmp1 p1'' ∨ ¬ ((p1'', y') ∈ l2))) ∨
      ∃ (x : β) (y : β) (p1' : α) (p1'' : α),
        (k = keySet cmp1 p1' ∧ (p1', x) ∈ l1) ∧
        (k = keySet cmp1 p1'' ∧ (p1'', y) ∈ l2) ∧
        cmp2 x y = .eq)
    {p : α × β} (hp : p ∈ l2) (hk : k = keySet cmp1 p.1) :
    ∃ (pa : α) (x : β), k = keySet cmp1 pa ∧ (pa, x) ∈ l1 ∧
      cmp2 x p.2 = .eq := by
  rcases hP with hnone | ⟨x, y, pa, pb, hpa, hpb, hval⟩
  · exfalso
    have hc := hnone p.2 p.1 p.2 p.1
    rcases hc.2 with hne | hnot
    · exact hne hk
    · exact hnot hp
  · rcases hpa with ⟨hka, hmemA⟩
    rcases hpb with ⟨hkb, hmemB⟩
    have hcmp : cmp1 p.1 pb = .eq := by
      have hset : keySet cmp1 p.1 = keySet cmp1 pb := hk.symm.trans hkb
      exact (keySetEq cmp1 p.1 pb hgood1).mp hset
    have huniq := strictSortedUnique cmp1 l2 p.1 p.2 pb y
      ⟨hgood1, hsorted2, hp, hmemB, hcmp⟩
    refine ⟨pa, x, hka, hmemA, ?_⟩
    rw [huniq.2]
    exact hval

private theorem keyClassProperty_of_fmapRel {α β : Type}
    [Nonempty α] [Nonempty β]
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (hgood : goodCmp cmp1 ∧ goodCmp cmp2)
    (t1 t2 : Map α β) (hinv1 : invariant cmp1 t1)
    (hinv2 : invariant cmp1 t2)
    (hrel : Flapjack.HolFiniteMapExact.fmapRel (fun x y : β => cmp2 x y = .eq)
      (toFmap cmp1 t1) (toFmap cmp1 t2)) :
    ∀ k : Set α,
      (∀ (y : β) (p1' : α) (y' : β) (p1'' : α),
        (k ≠ keySet cmp1 p1' ∨ ¬ ((p1', y) ∈ toAscList t1)) ∧
        (k ≠ keySet cmp1 p1'' ∨ ¬ ((p1'', y') ∈ toAscList t2))) ∨
      ∃ (x : β) (y : β) (p1' : α) (p1'' : α),
        (k = keySet cmp1 p1' ∧ (p1', x) ∈ toAscList t1) ∧
        (k = keySet cmp1 p1'' ∧ (p1'', y) ∈ toAscList t2) ∧
        cmp2 x y = .eq := by
  intro k
  have hopt := (Flapjack.HolFiniteMapExact.fmapRelOptrelFlookup
    (fun x y : β => cmp2 x y = .eq)
    (toFmap cmp1 t1) (toFmap cmp1 t2)).mp hrel k
  cases hl1 : (toFmap cmp1 t1).lookup k with
  | none =>
    have hnone1 := not_mem_toAscList_of_lookup_none cmp1 t1
      ⟨hgood.1, hinv1⟩ k hl1
    cases hl2 : (toFmap cmp1 t2).lookup k with
    | none =>
      have hnone2 := not_mem_toAscList_of_lookup_none cmp1 t2
        ⟨hgood.1, hinv2⟩ k hl2
      left
      intro y p1' y' p1''
      exact ⟨hnone1 p1' y, hnone2 p1'' y'⟩
    | some y =>
      rw [hl1, hl2] at hopt
      have hfalse : False := by
        simp only [Flapjack.optionRel] at hopt
      exact hfalse.elim
  | some x =>
    cases hl2 : (toFmap cmp1 t2).lookup k with
    | none =>
      rw [hl1, hl2] at hopt
      have hfalse : False := by
        simp only [Flapjack.optionRel] at hopt
      exact hfalse.elim
    | some y =>
      have hxy : cmp2 x y = .eq := by
        rw [hl1, hl2] at hopt
        simpa [Flapjack.optionRel] using hopt
      obtain ⟨p, hp, hkey, hval⟩ :=
        exists_toAscList_entry_of_lookup cmp1 t1 ⟨hgood.1, hinv1⟩ k x hl1
      obtain ⟨q, hq, hkey2, hval2⟩ :=
        exists_toAscList_entry_of_lookup cmp1 t2 ⟨hgood.1, hinv2⟩ k y hl2
      rcases p with ⟨p1, p2⟩
      rcases q with ⟨q1, q2⟩
      simp only at hp hkey hval hq hkey2 hval2
      right
      refine ⟨x, y, p1, q1, ⟨hkey.symm, ?_⟩, ⟨hkey2.symm, ?_⟩, hxy⟩
      · simpa [hval] using hp
      · simpa [hval2] using hq

/-- HOL `compare_lem2`: extending a take-prefix comparison of two sorted
key/value lists by one position, provided each key class is either absent
from both lists or has a value-related pair across them.
Length note: HOL is 121 lines (3370-3490), Lean is 168 lines, plus 101 lines
of new helpers written for it (269 total, about 2.2x, disclosed over 2x).
The existing strictSortedUnique and strictSortedEqEl helpers are counted in
their own rows. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_lem2"
  (total_function_inhabitants := [α, β])]
theorem compareLem2 {α β : Type} [Nonempty α] [Nonempty β]
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (n : Nat) (l1 l2 : List (α × β))
    (h : goodCmp cmp1 ∧ goodCmp cmp2 ∧
      (∀ k : Set α,
        (∀ (y : β) (p1' : α) (y' : β) (p1'' : α),
          (k ≠ keySet cmp1 p1' ∨ ¬ ((p1', y) ∈ l1)) ∧
          (k ≠ keySet cmp1 p1'' ∨ ¬ ((p1'', y') ∈ l2))) ∨
        ∃ (x : β) (y : β) (p1' : α) (p1'' : α),
          (k = keySet cmp1 p1' ∧ (p1', x) ∈ l1) ∧
          (k = keySet cmp1 p1'' ∧ (p1'', y) ∈ l2) ∧
          cmp2 x y = .eq) ∧
      holSorted (fun p q : α × β => cmp1 p.1 q.1 = .lt) l2 ∧
      holSorted (fun p q : α × β => cmp1 p.1 q.1 = .lt) l1 ∧
      n ≤ l1.length ∧ n ≤ l2.length ∧
      List.Forall₂ (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq)
        (l1.take n) (l2.take n) ∧
      n ≠ l1.length) :
    n ≠ l2.length ∧
      (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq)
        (holEl n l1) (holEl n l2) := by
  rcases h with ⟨hgood1, hgood2, hP, hsorted2, hsorted1,
    hn1, hn2, htake, hne1⟩
  have hn_lt1 : n < l1.length := by omega
  let p1 := holEl n l1
  have hp1_get : p1 = l1[n]'hn_lt1 := holEl_eq_getElem n l1 hn_lt1
  have hp1_mem : p1 ∈ l1 := by
    rw [hp1_get]
    exact List.getElem_mem hn_lt1
  have hleft := keyClassWitness_of_left_mem cmp1 cmp2 hgood1 hsorted1
    (hP (keySet cmp1 p1.1)) hp1_mem rfl
  rcases hleft with ⟨pb, y0, hkb, hpbMem, hval⟩
  have hn_ne2 : n ≠ l2.length := by
    intro hn_eq
    obtain ⟨m, hm_lt2, hm_eq⟩ := List.mem_iff_getElem.mp hpbMem
    have hm_lt_n : m < n := by omega
    have hm_lt1 : m < l1.length := by omega
    have hrel_m := forall₂_take_getElem hn1 hn2 htake hm_lt_n
    have hrel_m' : pairCmp cmp1 cmp2 (l1[m]'hm_lt1) (pb, y0) = .eq := by
      simpa [hm_eq] using hrel_m
    rcases (pairCmpEqComponents cmp1 cmp2 (l1[m]'hm_lt1) (pb, y0)).mp hrel_m'
      with ⟨hcmp_m_pb, _⟩
    have hp1_fst : p1.1 = (l1[n]'hn_lt1).1 := by rw [hp1_get]
    have hpb_ln : cmp1 pb (l1[n]'hn_lt1).1 = .eq := by
      have hset : keySet cmp1 pb = keySet cmp1 (l1[n]'hn_lt1).1 := by
        rw [← hp1_fst]
        exact hkb.symm
      exact (keySetEq cmp1 pb (l1[n]'hn_lt1).1 hgood1).mp hset
    have hcmp_mn : cmp1 (l1[m]'hm_lt1).1 (l1[n]'hn_lt1).1 = .eq :=
      hgood1.2.2.2.2.2.1 (l1[m]'hm_lt1).1 pb (l1[n]'hn_lt1).1
        ⟨hcmp_m_pb, hpb_ln⟩
    have hcmp_hol : cmp1 (holEl m l1).1 (holEl n l1).1 = .eq := by
      rw [holEl_eq_getElem m l1 hm_lt1, holEl_eq_getElem n l1 hn_lt1]
      exact hcmp_mn
    have hm_eq_n := strictSortedEqEl cmp1 l1 m n
      ⟨hgood1, hsorted1, hcmp_hol, hm_lt1, hn_lt1⟩
    omega
  have hn_lt2 : n < l2.length := by omega
  let p2 := holEl n l2
  have hp2_get : p2 = l2[n]'hn_lt2 := holEl_eq_getElem n l2 hn_lt2
  have hp2_mem : p2 ∈ l2 := by
    rw [hp2_get]
    exact List.getElem_mem hn_lt2
  obtain ⟨n', hn'_lt2, hn'_eq⟩ := List.mem_iff_getElem.mp hpbMem
  have hn'_eq_n : n' = n := by
    rcases lt_trichotomy n' n with hlt | heq | hgt
    · have hn'_lt1 : n' < l1.length := by omega
      have hrel_n' := forall₂_take_getElem hn1 hn2 htake hlt
      have hrel_n'' : pairCmp cmp1 cmp2 (l1[n']'hn'_lt1) (pb, y0) = .eq := by
        simpa [hn'_eq] using hrel_n'
      rcases (pairCmpEqComponents cmp1 cmp2 (l1[n']'hn'_lt1) (pb, y0)).mp
        hrel_n'' with ⟨hcmp_n'_pb, _⟩
      have hp1_fst : p1.1 = (l1[n]'hn_lt1).1 := by rw [hp1_get]
      have hpb_ln : cmp1 pb (l1[n]'hn_lt1).1 = .eq := by
        have hset : keySet cmp1 pb = keySet cmp1 (l1[n]'hn_lt1).1 := by
          rw [← hp1_fst]
          exact hkb.symm
        exact (keySetEq cmp1 pb (l1[n]'hn_lt1).1 hgood1).mp hset
      have hcmp_n'_ln : cmp1 (l1[n']'hn'_lt1).1 (l1[n]'hn_lt1).1 = .eq :=
        hgood1.2.2.2.2.2.1 (l1[n']'hn'_lt1).1 pb (l1[n]'hn_lt1).1
          ⟨hcmp_n'_pb, hpb_ln⟩
      have hcmp_hol : cmp1 (holEl n' l1).1 (holEl n l1).1 = .eq := by
        rw [holEl_eq_getElem n' l1 hn'_lt1, holEl_eq_getElem n l1 hn_lt1]
        exact hcmp_n'_ln
      have hnm := strictSortedEqEl cmp1 l1 n' n
        ⟨hgood1, hsorted1, hcmp_hol, hn'_lt1, hn_lt1⟩
      omega
    · exact heq
    · have hsorted_p2_pb : cmp1 p2.1 pb = .lt := by
        have hlt_l2 := sorted_key_lt cmp1 hgood1 hsorted2 hn_lt2 hn'_lt2 hgt
        have hp2_fst : p2.1 = (l2[n]'hn_lt2).1 := by rw [hp2_get]
        have hn'_fst : (l2[n']'hn'_lt2).1 = pb := by
          rw [hn'_eq]
        simpa [hp2_fst, hn'_fst] using hlt_l2
      have hright := keyClassWitness_of_right_mem cmp1 cmp2 hgood1 hsorted2
        (hP (keySet cmp1 p2.1)) hp2_mem rfl
      rcases hright with ⟨pa', x1, hka', hpa'Mem, hval'⟩
      obtain ⟨n'', hn''_lt1, hn''_eq⟩ := List.mem_iff_getElem.mp hpa'Mem
      rcases lt_trichotomy n'' n with hlt'' | heq'' | hgt''
      · have hn''_lt2 : n'' < l2.length := by omega
        have hrel_n'' := forall₂_take_getElem hn1 hn2 htake hlt''
        have hrel_n''' : pairCmp cmp1 cmp2 (pa', x1) (l2[n'']'hn''_lt2) = .eq := by
          simpa [hn''_eq] using hrel_n''
        rcases (pairCmpEqComponents cmp1 cmp2 (pa', x1)
          (l2[n'']'hn''_lt2)).mp hrel_n''' with ⟨hcmp_pa'_l2, _⟩
        have hp2_fst : (l2[n]'hn_lt2).1 = p2.1 := by rw [hp2_get]
        have hkey_pa'_p2 : keySet cmp1 pa' = keySet cmp1 (l2[n]'hn_lt2).1 := by
          rw [hp2_fst, ← hka']
        have hcmp_pa'_ln : cmp1 pa' (l2[n]'hn_lt2).1 = .eq :=
          (keySetEq cmp1 pa' (l2[n]'hn_lt2).1 hgood1).mp hkey_pa'_p2
        have hcmp_ln''_ln : cmp1 (l2[n'']'hn''_lt2).1
            (l2[n]'hn_lt2).1 = .eq :=
          hgood1.2.2.2.2.2.1 (l2[n'']'hn''_lt2).1 pa'
            (l2[n]'hn_lt2).1 ⟨hgood1.2.1 pa' (l2[n'']'hn''_lt2).1 hcmp_pa'_l2,
              hcmp_pa'_ln⟩
        have hcmp_hol : cmp1 (holEl n'' l2).1 (holEl n l2).1 = .eq := by
          rw [holEl_eq_getElem n'' l2 hn''_lt2, holEl_eq_getElem n l2 hn_lt2]
          exact hcmp_ln''_ln
        have hnm := strictSortedEqEl cmp1 l2 n'' n
          ⟨hgood1, hsorted2, hcmp_hol, hn''_lt2, hn_lt2⟩
        omega
      · have hp1_pair : p1 = (pa', x1) := by
          rw [hp1_get]
          simpa [← heq''] using hn''_eq
        have hpa'_p1 : pa' = p1.1 := by
          have := congrArg Prod.fst hp1_pair
          exact this.symm
        have hkey_p2_pb : keySet cmp1 p2.1 = keySet cmp1 pb := by
          rw [hka', hpa'_p1]
          exact hkb
        have hcmp_p2_pb : cmp1 p2.1 pb = .eq :=
          (keySetEq cmp1 p2.1 pb hgood1).mp hkey_p2_pb
        rw [hcmp_p2_pb] at hsorted_p2_pb
        simp at hsorted_p2_pb
      · have h_p1_pa' : cmp1 p1.1 pa' = .lt := by
          have hlt_l1 := sorted_key_lt cmp1 hgood1 hsorted1 hn_lt1 hn''_lt1 hgt''
          have hp1_fst : p1.1 = (l1[n]'hn_lt1).1 := by rw [hp1_get]
          have hn''_fst : (l1[n'']'hn''_lt1).1 = pa' := by
            rw [hn''_eq]
          simpa [hp1_fst, hn''_fst] using hlt_l1
        have hkey_pb_p1 : keySet cmp1 pb = keySet cmp1 p1.1 := hkb.symm
        have h_pb_p1 : cmp1 pb p1.1 = .eq :=
          (keySetEq cmp1 pb p1.1 hgood1).mp hkey_pb_p1
        have h_pa'_p2 : cmp1 pa' p2.1 = .eq := by
          have hset : keySet cmp1 pa' = keySet cmp1 p2.1 := hka'.symm
          exact (keySetEq cmp1 pa' p2.1 hgood1).mp hset
        have h_p2_p1 : cmp1 p2.1 p1.1 = .lt :=
          hgood1.2.2.2.2.1 p2.1 pb p1.1 ⟨hsorted_p2_pb, h_pb_p1⟩
        have h_p2_pa' : cmp1 p2.1 pa' = .lt :=
          hgood1.2.2.2.2.2.2 p2.1 p1.1 pa' ⟨h_p2_p1, h_p1_pa'⟩
        have h_p2_p2 : cmp1 p2.1 p2.1 = .lt :=
          hgood1.2.2.2.2.1 p2.1 pa' p2.1 ⟨h_p2_pa', h_pa'_p2⟩
        have hrefl := hgood1.1 p2.1
        rw [h_p2_p2] at hrefl
        simp at hrefl
  have hp2_pair : p2 = (pb, y0) := by
    have hln : l2[n]'hn_lt2 = (pb, y0) := by
      simpa [hn'_eq_n] using hn'_eq
    exact hp2_get.trans hln
  have hcmp1 : cmp1 p1.1 pb = .eq :=
    (keySetEq cmp1 p1.1 pb hgood1).mp hkb
  have hcmp2 : cmp2 p1.2 y0 = .eq := hval
  refine ⟨hn_ne2, ?_⟩
  change pairCmp cmp1 cmp2 p1 p2 = .eq
  rw [hp2_pair]
  exact (pairCmpEqComponents cmp1 cmp2 p1 (pb, y0)).mpr ⟨hcmp1, hcmp2⟩

/-- HOL `compare_thm1`: equal comparison of two invariant trees implies the
pointwise value relation on their semantic finite maps.
Length note: HOL is 55 lines (3247-3301), Lean is 69 lines, plus 113 lines of
new helpers it uses in this group (182 total, about 3.3x, disclosed over 2x).
The total-function qualifier renders HOL FAPPLY through fmapRel, inherited
from the tagged fmapRel definition. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_thm1"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])
  (total_function_inhabitants := [β])]
theorem compareThm1 {α β : Type} [Nonempty β]
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (t1 t2 : Map α β)
    (h : goodCmp cmp1 ∧ goodCmp cmp2 ∧ invariant cmp1 t1 ∧
      invariant cmp1 t2 ∧ compare cmp1 cmp2 t1 t2 = .eq) :
    Flapjack.HolFiniteMapExact.fmapRel (fun x y : β => cmp2 x y = .eq)
      (toFmap cmp1 t1) (toFmap cmp1 t2) := by
  rcases h with ⟨hgood1, hgood2, hinv1, hinv2, hcompare⟩
  have hgood : goodCmp cmp1 ∧ goodCmp cmp2 := ⟨hgood1, hgood2⟩
  have hlist : List.Forall₂ (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq)
      (toAscList t1) (toAscList t2) := by
    rw [compare] at hcompare
    exact (listCmpEqualListRel (pairCmp cmp1 cmp2)
      (toAscList t1) (toAscList t2)).mp hcompare
  have hspec1 := toAscListThm cmp1 t1 ⟨hgood1, hinv1⟩
  have hspec2 := toAscListThm cmp1 t2 ⟨hgood1, hinv2⟩
  apply (Flapjack.HolFiniteMapExact.fmapRelOptrelFlookup
    (fun x y : β => cmp2 x y = .eq)
    (toFmap cmp1 t1) (toFmap cmp1 t2)).mpr
  intro k
  cases hl1 : (toFmap cmp1 t1).lookup k with
  | none =>
    cases hl2 : (toFmap cmp1 t2).lookup k with
    | none =>
      simp [Flapjack.optionRel]
    | some v2 =>
      exfalso
      have hmemList : (k, v2) ∈ Flapjack.fmapToAlist (toFmap cmp1 t2) :=
        (mem_fmapToAlist _ _).mpr hl2
      have hmemSet : (k, v2) ∈
          {p | p ∈ Flapjack.fmapToAlist (toFmap cmp1 t2)} := hmemList
      rw [← hspec2.2] at hmemSet
      have hlistSym := forall₂_pairCmp_eq_symm cmp1 cmp2 hgood hlist
      rcases forall₂_pairCmp_liftKey_values cmp1 cmp2 hgood
        (toAscList t2) (toAscList t1) hlistSym k v2 hmemSet with
        ⟨v1, hmemT1, _⟩
      have hmemF1 : (k, v1) ∈ Flapjack.fmapToAlist (toFmap cmp1 t1) := by
        have hmemSet1 : (k, v1) ∈
            {p | p ∈ Flapjack.fmapToAlist (toFmap cmp1 t1)} := by
          rw [← hspec1.2]
          exact hmemT1
        exact hmemSet1
      have hlook1 : (toFmap cmp1 t1).lookup k = some v1 :=
        (mem_fmapToAlist _ _).mp hmemF1
      rw [hl1] at hlook1
      cases hlook1
  | some v1 =>
    have hmemList : (k, v1) ∈ Flapjack.fmapToAlist (toFmap cmp1 t1) :=
      (mem_fmapToAlist _ _).mpr hl1
    have hmemSet : (k, v1) ∈
        {p | p ∈ Flapjack.fmapToAlist (toFmap cmp1 t1)} := hmemList
    rw [← hspec1.2] at hmemSet
    rcases forall₂_pairCmp_liftKey_values cmp1 cmp2 hgood
      (toAscList t1) (toAscList t2) hlist k v1 hmemSet with
      ⟨v2, hmemT2, hval⟩
    have hmemF2 : (k, v2) ∈ Flapjack.fmapToAlist (toFmap cmp1 t2) := by
      have hmemSet2 : (k, v2) ∈
          {p | p ∈ Flapjack.fmapToAlist (toFmap cmp1 t2)} := by
        rw [← hspec2.2]
        exact hmemT2
      exact hmemSet2
    have hl2 : (toFmap cmp1 t2).lookup k = some v2 :=
      (mem_fmapToAlist _ _).mp hmemF2
    have hR : (fun x y : β => cmp2 x y = .eq) v1 v2 := hval
    simp [Flapjack.optionRel, hl2, hR]

/-- HOL `compare_thm2`: the pointwise value relation on semantic finite maps
forces the tree comparison to be equal.
Length note: HOL is 56 lines (3492-3547), Lean is 81 lines, plus 98 lines of
shared helpers in this group (179 total, about 3.2x, disclosed over 2x),
compareLem2 is counted in its own row. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_thm2"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])
  (total_function_inhabitants := [β])]
theorem compareThm2 {α β : Type} [Nonempty β]
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (t1 t2 : Map α β)
    (h : goodCmp cmp1 ∧ goodCmp cmp2 ∧ invariant cmp1 t1 ∧
      invariant cmp1 t2 ∧
      Flapjack.HolFiniteMapExact.fmapRel (fun x y : β => cmp2 x y = .eq)
        (toFmap cmp1 t1) (toFmap cmp1 t2)) :
    compare cmp1 cmp2 t1 t2 = .eq := by
  rcases h with ⟨hgood1, hgood2, hinv1, hinv2, hrel⟩
  have hgood : goodCmp cmp1 ∧ goodCmp cmp2 := ⟨hgood1, hgood2⟩
  rw [compare]
  apply (listCmpEqualListRel (pairCmp cmp1 cmp2)
    (toAscList t1) (toAscList t2)).mpr
  by_cases hα : Nonempty α
  · let _ : Nonempty α := hα
    have hP := keyClassProperty_of_fmapRel cmp1 cmp2 hgood t1 t2
      hinv1 hinv2 hrel
    have hspec1 := toAscListThm cmp1 t1 ⟨hgood1, hinv1⟩
    have hspec2 := toAscListThm cmp1 t2 ⟨hgood1, hinv2⟩
    let f : (α × β) → (α × β) → Bool := fun p q =>
      decide (pairCmp cmp1 cmp2 p q = .eq)
    have hbool : List.Forall₂ (fun a b => f a b = true)
        (toAscList t1) (toAscList t2) := by
      apply (listRelThm f (toAscList t1) (toAscList t2)).mpr
      intro n hnprem
      rcases hnprem with ⟨hn1, hn2, htakeBool, hne⟩
      have htake : List.Forall₂
          (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq)
          ((toAscList t1).take n) ((toAscList t2).take n) :=
        List.Forall₂.imp (fun a b hab => by simpa [f] using hab) htakeBool
      have hn_ne1 : n ≠ (toAscList t1).length := by
        intro heq1
        have hn_ne2 : n ≠ (toAscList t2).length := by
          intro heq2
          rcases hne with h | h
          · exact h heq1
          · exact h heq2
        have hlistSym := forall₂_pairCmp_eq_symm cmp1 cmp2 hgood htake
        have hPswap : ∀ k : Set α,
            (∀ (y : β) (p1' : α) (y' : β) (p1'' : α),
              (k ≠ keySet cmp1 p1' ∨ ¬ ((p1', y) ∈ toAscList t2)) ∧
              (k ≠ keySet cmp1 p1'' ∨ ¬ ((p1'', y') ∈ toAscList t1))) ∨
            ∃ (x : β) (y : β) (p1' : α) (p1'' : α),
              (k = keySet cmp1 p1' ∧ (p1', x) ∈ toAscList t2) ∧
              (k = keySet cmp1 p1'' ∧ (p1'', y) ∈ toAscList t1) ∧
              cmp2 x y = .eq := by
          intro k
          rcases hP k with hnone | hex
          · left
            intro y p1' y' p1''
            have hc := hnone y' p1'' y p1'
            exact ⟨hc.2, hc.1⟩
          · rcases hex with ⟨x, y, p1', p1'', h1, h2, hval⟩
            right
            exact ⟨y, x, p1'', p1', h2, h1, hgood2.2.1 x y hval⟩
        have hres := compareLem2 cmp1 cmp2 n (toAscList t2) (toAscList t1)
          ⟨hgood1, hgood2, hPswap, hspec1.1, hspec2.1,
            hn2, hn1, hlistSym, hn_ne2⟩
        exact hres.1 heq1
      have hres := compareLem2 cmp1 cmp2 n (toAscList t1) (toAscList t2)
        ⟨hgood1, hgood2, hP, hspec2.1, hspec1.1, hn1, hn2, htake, hn_ne1⟩
      refine ⟨hn_ne1, hres.1, ?_⟩
      simp [f, hres.2]
    have hforall : List.Forall₂
        (fun p q : α × β => pairCmp cmp1 cmp2 p q = .eq)
        (toAscList t1) (toAscList t2) :=
      List.Forall₂.imp (fun a b hab => by simpa [f] using hab) hbool
    exact hforall
  · have hnil1 : toAscList t1 = [] := by
      cases h : toAscList t1 with
      | nil => rfl
      | cons p rest => exact (hα ⟨p.1⟩).elim
    have hnil2 : toAscList t2 = [] := by
      cases h : toAscList t2 with
      | nil => rfl
      | cons p rest => exact (hα ⟨p.1⟩).elim
    simp [hnil1, hnil2]

/-- HOL `compare_thm`: tree comparison is equal exactly when the semantic
finite maps are related pointwise on their values.
Length note: HOL is 13 lines (3549-3561), Lean is 18 lines (about 1.4x,
under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])
  (total_function_inhabitants := [β])]
theorem compareThm {α β : Type} [Nonempty β]
    (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (t1 t2 : Map α β)
    (h : goodCmp cmp1 ∧ goodCmp cmp2 ∧ invariant cmp1 t1 ∧ invariant cmp1 t2) :
    compare cmp1 cmp2 t1 t2 = .eq ↔
      Flapjack.HolFiniteMapExact.fmapRel (fun x y : β => cmp2 x y = .eq)
        (toFmap cmp1 t1) (toFmap cmp1 t2) := by
  constructor
  · intro hcompare
    exact compareThm1 cmp1 cmp2 t1 t2
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hcompare⟩
  · intro hrel
    exact compareThm2 cmp1 cmp2 t1 t2
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hrel⟩

end Flapjack.Misc.BalancedMap
