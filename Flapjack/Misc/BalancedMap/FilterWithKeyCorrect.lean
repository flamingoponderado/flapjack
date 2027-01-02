module

public import Flapjack.Misc.BalancedMap.UnionWithKeyCorrect
public import Flapjack.Misc.BalancedMap.Choice
public import Flapjack.FiniteMap.DiffExact
public import Flapjack.Misc.BalancedMap.DeleteCorrect.Infrastructure

@[expose] public section

/-!
# Balanced-map filter correctness with HOL's `CHOICE`

Untagged ports of `filterWithKey_thm` and `filter_thm` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml`.
Their proof uses the `holChoice` rendering of HOL's `CHOICE`; no approved
qualifier records that rendering, so the declarations stay untagged.  Their
statements otherwise match HOL.
-/

namespace Flapjack.Misc.BalancedMap

open FiniteMap.Comparison
open Flapjack.HolFiniteMapExact

private def removedSet {κ ν : Type} [Nonempty κ] (f : κ → ν → Bool)
    (m : HolFiniteMapExact (Set κ) ν) : Set (Set κ) :=
  {q | ∃ v : ν, m.lookup q = some v ∧ f (holChoice q) v = false}

private theorem holChoice_filter_eq {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (f : κ → ν → Bool)
    (hresp : ∀ k1 k2 x, cmp k1 k2 = .eq → f k1 x = f k2 x)
    (k1 k2 : κ) (hkey : keySet cmp k1 = keySet cmp k2) (x : ν) :
    f (holChoice (keySet cmp k1)) x = f k2 x := by
  have hmem : holChoice (keySet cmp k1) ∈ keySet cmp k1 :=
    holChoice_mem (keySet cmp k1) ⟨k1, (keySetEquiv cmp hgood).1 k1⟩
  have hmem2 : holChoice (keySet cmp k1) ∈ keySet cmp k2 := by
    rw [← hkey]
    exact hmem
  exact hresp (holChoice (keySet cmp k1)) k2 x (hgood.2.1 k2 _ hmem2)

private theorem fdiff_lookup_congr {α β : Type}
    (m1 m2 : HolFiniteMapExact α β) (s1 s2 : Set α) (q : α)
    (hlook : m1.lookup q = m2.lookup q)
    (hmem : q ∈ s1 ↔ q ∈ s2) :
    (fdiff m1 s1).lookup q = (fdiff m2 s2).lookup q := by
  rw [lookup_fdiff, lookup_fdiff, hlook]
  by_cases h2 : q ∈ s2
  · have h1 : q ∈ s1 := hmem.mpr h2
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h1 : q ∉ s1 := fun h => h2 (hmem.mp h)
    rw [ite_eq_right h1, ite_eq_right h2]

private theorem fdiff_union_eq {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (f : κ → ν → Bool)
    (l r : Map κ ν)
    (hdisj : ∀ q : Set κ, (toFmap cmp l).lookup q ≠ none →
      (toFmap cmp r).lookup q ≠ none → False)
    (q : Set κ) :
    (fdiff ((toFmap cmp l).union (toFmap cmp r))
        (removedSet f ((toFmap cmp l).union (toFmap cmp r)))).lookup q =
      ((fdiff (toFmap cmp l) (removedSet f (toFmap cmp l))).union
        (fdiff (toFmap cmp r) (removedSet f (toFmap cmp r)))).lookup q := by
  classical
  simp only [lookup_fdiff, HolFiniteMapExact.lookup_union]
  cases hl : (toFmap cmp l).lookup q with
  | none =>
      cases hr : (toFmap cmp r).lookup q with
      | none =>
          simp_all [removedSet, HolFiniteMapExact.lookup_union]
      | some v =>
          simp_all [removedSet, HolFiniteMapExact.lookup_union]
  | some v =>
      have hrNone : (toFmap cmp r).lookup q = none := by
        cases hr : (toFmap cmp r).lookup q with
        | none => rfl
        | some w =>
            exact (hdisj q (by simp [hl]) (by simp [hr])).elim
      simp_all [removedSet, HolFiniteMapExact.lookup_union]
      by_cases hf : f (holChoice q) v = false
      · simp [hf]
      · simp [hf]

/-- HOL `filterWithKey_thm` with `CHOICE` rendered by `holChoice`
    (`Classical.epsilon`).  UNTAGGED because no approved qualifier records
    that rendering; the statement otherwise matches HOL.  Length note: HOL is
    67 lines (4071-4137); Lean is 146 lines plus shared helpers (about 199
    lines total, about 3x, disclosed over 2x). -/
theorem filterWithKeyThm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (f : κ → ν → Bool) (t : Map κ ν) (cmp : κ → κ → Ordering)
    (premise : goodCmp cmp ∧ invariant cmp t ∧
      (∀ k1 k2 x, cmp k1 k2 = .eq → f k1 x = f k2 x)) :
    invariant cmp (filterWithKey f t) ∧
      toFmap cmp (filterWithKey f t) =
        fdiff (toFmap cmp t)
          {q : Set κ | ∃ v : ν,
            (toFmap cmp t).lookup q = some v ∧ f (holChoice q) v = false} := by
  classical
  revert premise
  induction t with
  | tip =>
      intro premise
      constructor
      · trivial
      · apply HolFiniteMapExact.ext_lookup
        intro q
        rw [filterWithKey.eq_1, toFmap, fdiff, flookupDrestrict]
        simp [HolFiniteMapExact.lookup_empty]
  | bin cachedSize kx x l r ihl ihr =>
      intro premise
      rcases premise with ⟨hgood, hinv, hresp⟩
      rcases hinv with ⟨hs, hlo, hro, hbal, hil, hir⟩
      have hL := ihl ⟨hgood, hil, hresp⟩
      have hR := ihr ⟨hgood, hir, hresp⟩
      have hLmap : toFmap cmp (filterWithKey f l) =
          fdiff (toFmap cmp l) (removedSet f (toFmap cmp l)) := by
        simpa [removedSet] using hL.2
      have hRmap : toFmap cmp (filterWithKey f r) =
          fdiff (toFmap cmp r) (removedSet f (toFmap cmp r)) := by
        simpa [removedSet] using hR.2
      have hdisj : ∀ q : Set κ, (toFmap cmp l).lookup q ≠ none →
          (toFmap cmp r).lookup q ≠ none → False := by
        intro q hLq hRq
        have hD := (invProps cmp cachedSize kx x l r ⟨hgood,
          ⟨hs, hlo, hro, hbal, hil, hir⟩⟩).1
        exact Set.disjoint_left.mp hD hLq hRq
      have hordL : keyOrdered cmp kx (filterWithKey f l) .gt := by
        have hd : toFmap cmp (filterWithKey f l) =
            drestrict (toFmap cmp l) {q | q ∉ removedSet f (toFmap cmp l)} := by
          rw [hLmap, fdiff]
        exact keyOrdered_of_toFmap_drestrict cmp kx l (filterWithKey f l) .gt
          hgood hlo _ hd
      have hordR : keyOrdered cmp kx (filterWithKey f r) .lt := by
        have hd : toFmap cmp (filterWithKey f r) =
            drestrict (toFmap cmp r) {q | q ∉ removedSet f (toFmap cmp r)} := by
          rw [hRmap, fdiff]
        exact keyOrdered_of_toFmap_drestrict cmp kx r (filterWithKey f r) .lt
          hgood hro _ hd
      have hfilter : filterWithKey f (.bin cachedSize kx x l r) =
          if f kx x = true then
            link kx x (filterWithKey f l) (filterWithKey f r)
          else link2 (filterWithKey f l) (filterWithKey f r) := by
        rw [filterWithKey.eq_2]
      have hTkx : (toFmap cmp (.bin cachedSize kx x l r)).lookup
          (keySet cmp kx) = some x := by
        simp [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
      have hnoneL_kx : (toFmap cmp l).lookup (keySet cmp kx) = none :=
        lookup_keySet_none_of_keyOrdered cmp hgood kx l .gt hlo (by decide)
      have hnoneR_kx : (toFmap cmp r).lookup (keySet cmp kx) = none :=
        lookup_keySet_none_of_keyOrdered cmp hgood kx r .lt hro (by decide)
      have hTrestore : ∀ q : Set κ, q ≠ keySet cmp kx →
          (toFmap cmp (.bin cachedSize kx x l r)).lookup q =
            ((toFmap cmp l).union (toFmap cmp r)).lookup q := by
        intro q hq
        simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
          hq, ite_false]
      by_cases hf : f kx x = true
      · have hlink := linkThm kx x (filterWithKey f l) (filterWithKey f r) cmp
          ⟨hgood, hL.1, hR.1, hordL, hordR⟩
        rw [hfilter, ite_eq_left hf]
        refine ⟨hlink.1, ?_⟩
        rw [hlink.2, hLmap, hRmap]
        apply HolFiniteMapExact.ext_lookup
        intro q
        rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        by_cases hq : q = keySet cmp kx
        · subst hq
          have hfx : f (holChoice (keySet cmp kx)) x = true := by
            rw [holChoice_filter_eq cmp hgood f hresp kx kx rfl x]
            exact hf
          rw [ite_eq_left rfl, lookup_fdiff]
          simp [hTkx, hfx]
        · rw [ite_eq_right hq]
          have hTlook := hTrestore q hq
          have hmemSt : q ∈ removedSet f (toFmap cmp (.bin cachedSize kx x l r)) ↔
              q ∈ removedSet f ((toFmap cmp l).union (toFmap cmp r)) := by
            unfold removedSet
            constructor
            · rintro ⟨v, hv, hfv⟩
              exact ⟨v, hTlook.symm ▸ hv, hfv⟩
            · rintro ⟨v, hv, hfv⟩
              exact ⟨v, hTlook ▸ hv, hfv⟩
          change ((fdiff (toFmap cmp l) (removedSet f (toFmap cmp l))).union
              (fdiff (toFmap cmp r) (removedSet f (toFmap cmp r)))).lookup q =
            (fdiff (toFmap cmp (.bin cachedSize kx x l r))
              (removedSet f (toFmap cmp (.bin cachedSize kx x l r)))).lookup q
          exact (fdiff_union_eq cmp f l r hdisj q).symm.trans
            (fdiff_lookup_congr _ _ _ _ q hTlook hmemSt).symm
      · have hfFalse : f kx x = false := by
          cases h : f kx x with
          | true => exact (hf h).elim
          | false => rfl
        have hlink2 := link2Thm (filterWithKey f l) (filterWithKey f r) cmp kx
          ⟨hgood, hL.1, hR.1, hordL, hordR⟩
        rw [hfilter, ite_eq_right hf]
        refine ⟨hlink2.1, ?_⟩
        rw [hlink2.2, hLmap, hRmap]
        apply HolFiniteMapExact.ext_lookup
        intro q
        by_cases hq : q = keySet cmp kx
        · subst hq
          have hfx : f (holChoice (keySet cmp kx)) x = false := by
            rw [holChoice_filter_eq cmp hgood f hresp kx kx rfl x]
            exact hfFalse
          have hLnone : (fdiff (toFmap cmp l) (removedSet f (toFmap cmp l))).lookup
              (keySet cmp kx) = none := by
            rw [lookup_fdiff, hnoneL_kx]
            by_cases hm : keySet cmp kx ∈ removedSet f (toFmap cmp l)
            · simp [hm]
            · simp [hm]
          have hRnone : (fdiff (toFmap cmp r) (removedSet f (toFmap cmp r))).lookup
              (keySet cmp kx) = none := by
            rw [lookup_fdiff, hnoneR_kx]
            by_cases hm : keySet cmp kx ∈ removedSet f (toFmap cmp r)
            · simp [hm]
            · simp [hm]
          rw [HolFiniteMapExact.lookup_union, hLnone, hRnone]
          rw [lookup_fdiff]
          simp [hTkx, hfx]
        · have hTlook := hTrestore q hq
          have hmemSt : q ∈ removedSet f (toFmap cmp (.bin cachedSize kx x l r)) ↔
              q ∈ removedSet f ((toFmap cmp l).union (toFmap cmp r)) := by
            unfold removedSet
            constructor
            · rintro ⟨v, hv, hfv⟩
              exact ⟨v, hTlook.symm ▸ hv, hfv⟩
            · rintro ⟨v, hv, hfv⟩
              exact ⟨v, hTlook ▸ hv, hfv⟩
          change ((fdiff (toFmap cmp l) (removedSet f (toFmap cmp l))).union
              (fdiff (toFmap cmp r) (removedSet f (toFmap cmp r)))).lookup q =
            (fdiff (toFmap cmp (.bin cachedSize kx x l r))
              (removedSet f (toFmap cmp (.bin cachedSize kx x l r)))).lookup q
          exact (fdiff_union_eq cmp f l r hdisj q).symm.trans
            (fdiff_lookup_congr _ _ _ _ q hTlook hmemSt).symm

/-- HOL `filter_thm` (UNTAGGED because the proof uses the unapproved
    `holChoice` rendering through `filterWithKey_thm`; the statement matches
    HOL). -/
theorem filterThm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (f : ν → Bool) (t : Map κ ν) (cmp : κ → κ → Ordering)
    (premise : goodCmp cmp ∧ invariant cmp t) :
    invariant cmp (filter f t) ∧
      toFmap cmp (filter f t) =
        fdiff (toFmap cmp t)
          {q : Set κ | ∃ v : ν,
            (toFmap cmp t).lookup q = some v ∧ f v = false} := by
  rcases premise with ⟨hgood, hinv⟩
  have h := filterWithKeyThm (fun _ a => f a) t cmp
    ⟨hgood, hinv, fun _ _ _ _ => rfl⟩
  simpa [filter] using h

end Flapjack.Misc.BalancedMap
