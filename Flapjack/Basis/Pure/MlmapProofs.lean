module

public import Flapjack.Basis.Pure.Mlmap
public import Flapjack.Misc.BalancedMap.InvariantSemantics
public import Flapjack.Misc.BalancedMap.KeyOrderedSemantics
public import Flapjack.Misc.BalancedMap.LookupSemantics
public import Flapjack.FiniteMap.Comparison

@[expose] public section

/-! Semantic characterisations of the ordered-map predicates. -/
namespace Flapjack.Basis.Pure.Mlmap
open Flapjack.Misc.BalancedMap Flapjack.FiniteMap.Comparison

private theorem keyOrdered_lookup {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (root : κ) (dir : Ordering) (tree : Map κ ν)
    (ordered : keyOrdered cmp root tree dir) (key : κ) (value : ν)
    (found : Flapjack.Misc.BalancedMap.lookup cmp key tree = some value) :
    cmp root key = dir := by
  revert ordered found
  induction tree with
  | tip =>
    intro ordered found
    simp [Flapjack.Misc.BalancedMap.lookup] at found
  | bin n root' value' left right ihleft ihright =>
    intro ordered found
    rcases ordered with ⟨hroot, hleft, hright⟩
    rcases hgood with ⟨_, hsym, hswap, hEqLt, hLtEq, hEqEq, _⟩
    cases hc : cmp key root' with
    | eq =>
      simp only [Flapjack.Misc.BalancedMap.lookup, hc] at found
      cases found
      cases dir with
      | lt =>
        exact hLtEq root root' key ⟨hroot, hsym key root' hc⟩
      | eq =>
        exact hEqEq root root' key ⟨hroot, hsym key root' hc⟩
      | gt =>
        have hroot' : cmp root' root = .lt := (hswap root root').mp hroot
        have hkeyroot : cmp key root = .lt :=
          hEqLt key root' root ⟨hc, hroot'⟩
        exact (hswap root key).mpr hkeyroot
    | lt =>
      simp only [Flapjack.Misc.BalancedMap.lookup, hc] at found
      exact ihleft hleft found
    | gt =>
      simp only [Flapjack.Misc.BalancedMap.lookup, hc] at found
      exact ihright hright found

private theorem every_iff_lookup {κ ν : Type} (cmp : κ → κ → Ordering)
    (f : κ → ν → Bool) (hgood : goodCmp cmp)
    (htot : Flapjack.FiniteMap.Toto.totOrd cmp) (tree : Map κ ν)
    (hinv : invariant cmp tree) :
    every f tree = true ↔
      ∀ (k : κ) (v : ν),
        Flapjack.Misc.BalancedMap.lookup cmp k tree = some v → f k v = true := by
  revert hinv
  induction tree with
  | tip =>
    intro hinv
    simp [every, Flapjack.Misc.BalancedMap.lookup]
  | bin n root value left right ihleft ihright =>
    intro hinv
    have hinvL : invariant cmp left := hinv.2.2.2.2.1
    have hinvR : invariant cmp right := hinv.2.2.2.2.2
    have hordL : keyOrdered cmp root left .gt := hinv.2.1
    have hordR : keyOrdered cmp root right .lt := hinv.2.2.1
    have ihL := ihleft hinvL
    have ihR := ihright hinvR
    constructor
    · intro hall k v found
      cases hroot : f root value with
      | false => simp [every, hroot] at hall
      | true =>
        cases hleft : every f left with
        | false => simp [every, hroot, hleft] at hall
        | true =>
          have hright : every f right = true := by
            simpa [every, hroot, hleft] using hall
          have leftProp := ihL.mp hleft
          have rightProp := ihR.mp hright
          simp only [Flapjack.Misc.BalancedMap.lookup] at found
          cases hc : cmp k root with
          | eq =>
            simp only [hc] at found
            have hv : value = v := Option.some.inj found
            have hk : k = root := (htot.1 k root).mp hc
            cases hv
            cases hk
            exact hroot
          | lt =>
            simp only [hc] at found
            exact leftProp k v found
          | gt =>
            simp only [hc] at found
            exact rightProp k v found
    · intro hall
      have rootProp : f root value = true := by
        apply hall root value
        simp [Flapjack.Misc.BalancedMap.lookup, hgood.1 root]
      have leftProp : every f left = true := by
        apply ihL.mpr
        intro k v found
        have hcmp := keyOrdered_lookup cmp hgood root .gt left hordL k v found
        have hkroot : cmp k root = .lt := (hgood.2.2.1 root k).mp hcmp
        apply hall k v
        simp only [Flapjack.Misc.BalancedMap.lookup, hkroot]
        exact found
      have rightProp : every f right = true := by
        apply ihR.mpr
        intro k v found
        have hcmp := keyOrdered_lookup cmp hgood root .lt right hordR k v found
        have hkroot : cmp k root = .gt := (hgood.2.2.1 k root).mpr hcmp
        apply hall k v
        simp only [Flapjack.Misc.BalancedMap.lookup, hkroot]
        exact found
      simp [every, rootProp, leftProp, rightProp]

/-- HOL `all_thm` (`mlmapScript.sml`): under `map_ok`, the ordered-map
universal predicate is exactly universal quantification over successful
lookups. Length note: HOL is 10 lines (461-470); Lean is 9 lines plus the shared
keyOrdered_lookup (34 lines) and every_iff_lookup (68 lines) helpers, 111
lines total (11.1x, disclosed over 2x). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "all_thm"]
theorem all_thm {α β : Type} (t : Mlmap α β) (f : α → β → Bool) (h : mapOk t) :
    Mlmap.all f t = true ↔
      ∀ (k : α) (v : β), Mlmap.lookup t k = some v → f k v = true := by
  cases t with
  | mk cmp tree =>
    rcases h with ⟨hinv, htot⟩
    have hgood := totOrderImpGoodCmp cmp htot
    simpa only [Mlmap.all, Mlmap.lookup] using
      every_iff_lookup cmp f hgood htot tree hinv

private theorem exists_step_bool (a b c : Bool) :
    (if a = true then true else if (!b) = true then true else !c) =
      !(if (!a) = true then (if b = true then c else false) else false) := by
  cases a with
  | false =>
      cases b with
      | false =>
          cases c with
          | false => rfl
          | true => rfl
      | true =>
          cases c with
          | false => rfl
          | true => rfl
  | true =>
      cases b with
      | false =>
          cases c with
          | false => rfl
          | true => rfl
      | true =>
          cases c with
          | false => rfl
          | true => rfl

private theorem exists_eq_not_every {κ ν : Type} (f : κ → ν → Bool)
    (tree : Map κ ν) :
    Flapjack.Misc.BalancedMap.«exists» f tree =
      !(every (fun k v => !(f k v)) tree) := by
  induction tree with
  | tip => rfl
  | bin _ root value left right ihleft ihright =>
      simp only [Flapjack.Misc.BalancedMap.«exists», every, ihleft, ihright]
      exact exists_step_bool (f root value)
        (every (fun k v => !(f k v)) left) (every (fun k v => !(f k v)) right)

private theorem exists_iff_lookup {κ ν : Type} (cmp : κ → κ → Ordering)
    (f : κ → ν → Bool) (hgood : goodCmp cmp) (htot : Flapjack.FiniteMap.Toto.totOrd cmp)
    (tree : Map κ ν) (hinv : invariant cmp tree) :
    Flapjack.Misc.BalancedMap.«exists» f tree = true ↔
      ∃ (k : κ) (v : ν),
        Flapjack.Misc.BalancedMap.lookup cmp k tree = some v ∧ f k v = true := by
  classical
  have hall := every_iff_lookup cmp (fun k v => !(f k v)) hgood htot tree hinv
  rw [exists_eq_not_every]
  cases he : every (fun k v => !(f k v)) tree with
  | false =>
    simp only [Bool.not_false, true_iff]
    have hnot : ¬ ∀ (k : κ) (v : ν),
        Flapjack.Misc.BalancedMap.lookup cmp k tree = some v →
          (!(f k v)) = true := by
      intro h
      have htrue := hall.mpr h
      rw [he] at htrue
      exact Bool.false_ne_true htrue
    push Not at hnot
    obtain ⟨k, v, hlook, hfv⟩ := hnot
    refine ⟨k, v, hlook, ?_⟩
    cases h : f k v with
    | false => simp_all
    | true => simp_all
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    rintro ⟨k, v, hlook, hfv⟩
    have hg := hall.mp he k v hlook
    cases h : f k v with
    | false => simp_all
    | true => simp_all

/-- HOL `exists_thm` (`mlmapScript.sml`): under `map_ok`, the ordered-map
existential predicate is exactly existential quantification over successful
lookups. Length note: HOL is 10 lines (472-481); Lean is 9 lines plus the shared
keyOrdered_lookup (34 lines), every_iff_lookup (68 lines), exists_step_bool
(24 lines), exists_eq_not_every (10 lines) and exists_iff_lookup (32 lines)
helpers, 177 lines total (17.7x, disclosed over 2x). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "exists_thm"]
theorem exists_thm {α β : Type} (t : Mlmap α β) (f : α → β → Bool) (h : mapOk t) :
    Mlmap.«exists» f t = true ↔
      ∃ (k : α) (v : β), Mlmap.lookup t k = some v ∧ f k v = true := by
  cases t with
  | mk cmp tree =>
    rcases h with ⟨hinv, htot⟩
    have hgood := totOrderImpGoodCmp cmp htot
    simpa only [Mlmap.«exists», Mlmap.lookup] using
      exists_iff_lookup cmp f hgood htot tree hinv

end Flapjack.Basis.Pure.Mlmap
