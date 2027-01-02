module

public import Flapjack.Misc.BalancedMap.InsertAuxCorrect
public import Flapjack.Misc.BalancedMap.DeleteCorrect
public import Flapjack.Misc.BalancedMap.OrderTrans
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.FiniteMap.FunionFupdateExact

@[expose] public section

/-!
# Balanced-map `link` and `link2` correctness

Ports `link_balanced_lem1/2/3`, `link2_balanced_lem/2`, `Theorem link_thm` and
`Theorem link2_thm` (`balanced_mapScript.sml:2216-2438`).
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link_balanced_lem1"]
theorem linkBalancedLem1 (r rz l : Nat)
    (h : balanced r rz ∧ delta * (l + 1) < r + (rz + 1)) :
    almostBalancedL (l + (r + 2)) rz := by
  simp only [almostBalancedL, balancedLinear, delta] at h ⊢
  split_ifs at h ⊢
  all_goals omega

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link_balanced_lem2"]
theorem linkBalancedLem2 (r l ly : Nat)
    (h : balanced ly l ∧ ¬(delta * (l + (ly + 1)) < r + 1) ∧
      delta * (r + 1) < l + (ly + 1)) :
    almostBalancedR ly (Nat.succ (l + r) + 1) := by
  simp only [almostBalancedR, balancedLinear, delta, Nat.succ_eq_add_one] at h ⊢
  split_ifs at h ⊢
  all_goals omega

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link_balanced_lem3"]
theorem linkBalancedLem3 (r l : Nat)
    (h : ¬(delta * (l + 1) < r + 1) ∧ ¬(delta * (r + 1) < l + 1)) :
    balanced (l + 1) (r + 1) := by
  simp only [balancedLinear, delta] at h ⊢
  omega

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link2_balanced_lem"]
theorem link2BalancedLem (lx l r ry : Nat)
    (h : balanced lx l ∧ balanced r ry ∧
      delta * (l + lx + 1) < r + ry + 1) :
    almostBalancedL (l + lx + r + 1) ry := by
  simp only [almostBalancedL, balancedLinear, delta] at h ⊢
  split_ifs at h ⊢
  all_goals omega

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link2_balanced_lem2"]
theorem link2BalancedLem2 (lx l r ry : Nat)
    (h : balanced lx l ∧ balanced r ry ∧
      ¬(delta * (l + lx + 1) < r + ry + 1) ∧
      delta * (r + ry + 1) < l + lx + 1) :
    almostBalancedR lx (l + r + ry + 1) := by
  simp only [almostBalancedR, balancedLinear, delta] at h ⊢
  split_ifs at h ⊢
  all_goals omega

private theorem union_assoc {α β : Type} (a b c : HolFiniteMapExact α β) :
    (a.union b).union c = a.union (b.union c) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  simp only [HolFiniteMapExact.lookup_union]
  cases ha : a.lookup q
  all_goals cases hb : b.lookup q
  all_goals simp_all

private theorem balanced_of_not_delta_lt (a b : Nat)
    (h1 : ¬ (delta * a < b)) (h2 : ¬ (delta * b < a)) : balanced a b := by
  have ha : b ≤ delta * a := Nat.le_of_not_lt h1
  have hb : a ≤ delta * b := Nat.le_of_not_lt h2
  unfold balanced
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, Nat.max_eq_right hab]
    exact Or.inr ha
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le hab)
    rw [Nat.min_eq_right hba, Nat.max_eq_left hba]
    exact Or.inr hb

private theorem invariant_bin_size {κ ν : Type} (cmp : κ → κ → Ordering)
    {s : Nat} {k : κ} {v : ν} {l r : Map κ ν}
    (h : invariant cmp (.bin s k v l r)) :
    s = 1 + size l + size r := by
  have hs := h.1
  have hl := structureSizeThm cmp l h.2.2.2.2.1
  have hr := structureSizeThm cmp r h.2.2.2.2.2
  rw [hs, hl, hr]

private theorem disjoint_domains_of_keyOrdered {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (key : κ)
    (left right : Map κ ν)
    (hleft : keyOrdered cmp key left .gt)
    (hright : keyOrdered cmp key right .lt) :
    Disjoint (toFmap cmp left).domain (toFmap cmp right).domain := by
  apply Set.disjoint_left.mpr
  intro q hqL hqR
  simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hqL hqR
  have hgt := (keyOrderedToFmap cmp key left .gt hgood).mp hleft q hqL
  have hlt := (keyOrderedToFmap cmp key right .lt hgood).mp hright q hqR
  obtain ⟨x, hx⟩ := toFmapKeySet cmp q left hqL
  rw [hx] at hgt hlt
  have hgx : cmp key x = .gt := (keySetCmpThm cmp key x .gt hgood).mp hgt
  have hlx : cmp key x = .lt := (keySetCmpThm cmp key x .lt hgood).mp hlt
  cases hgx.symm.trans hlx

private theorem lookup_keySet_none_of_order_gt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (key : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp key tree .gt) :
    (toFmap cmp tree).lookup (keySet cmp key) = none := by
  by_contra hdef
  have hgt := (keyOrderedToFmap cmp key tree .gt hgood).mp horder _ hdef
  have heq := (keySetCmpThm cmp key key .gt hgood).mp hgt
  cases heq.symm.trans (hgood.1 key)

private theorem lookup_keySet_none_of_order_lt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (key : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp key tree .lt) :
    (toFmap cmp tree).lookup (keySet cmp key) = none := by
  by_contra hdef
  have hlt := (keyOrderedToFmap cmp key tree .lt hgood).mp horder _ hdef
  have heq := (keySetCmpThm cmp key key .lt hgood).mp hlt
  cases heq.symm.trans (hgood.1 key)

private theorem size_of_union_result {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (key : κ)
    (left right tree : Map κ ν) (hinvLeft : invariant cmp left)
    (hinvRight : invariant cmp right) (hinvTree : invariant cmp tree)
    (hleft : keyOrdered cmp key left .gt)
    (hright : keyOrdered cmp key right .lt)
    (hmap : toFmap cmp tree = (toFmap cmp left).union (toFmap cmp right)) :
    size tree = size left + size right := by
  classical
  have hdisj := disjoint_domains_of_keyOrdered cmp hgood key left right hleft hright
  have hcard : (toFmap cmp tree).card =
      ((toFmap cmp left).union (toFmap cmp right)).card := by rw [hmap]
  rw [sizeThm cmp tree ⟨hgood, hinvTree⟩, hcard,
    HolFiniteMapExact.card_union_disjoint _ _ hdisj,
    ← sizeThm cmp left ⟨hgood, hinvLeft⟩,
    ← sizeThm cmp right ⟨hgood, hinvRight⟩]

private theorem size_of_union_update_result {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (key : κ) (value : ν)
    (left right tree : Map κ ν) (hinvLeft : invariant cmp left)
    (hinvRight : invariant cmp right) (hinvTree : invariant cmp tree)
    (hleft : keyOrdered cmp key left .gt)
    (hright : keyOrdered cmp key right .lt)
    (hmap : toFmap cmp tree =
      ((toFmap cmp left).union (toFmap cmp right)).updateEq
        (keySet cmp key, value)) :
    size tree = size left + size right + 1 := by
  classical
  have hdisj := disjoint_domains_of_keyOrdered cmp hgood key left right hleft hright
  have hkeyLeft := lookup_keySet_none_of_order_gt cmp hgood key left hleft
  have hkeyRight := lookup_keySet_none_of_order_lt cmp hgood key right hright
  have hunionNone :
      ((toFmap cmp left).union (toFmap cmp right)).lookup
        (keySet cmp key) = none := by
    rw [HolFiniteMapExact.lookup_union, hkeyLeft, hkeyRight]
  have hcard : (toFmap cmp tree).card =
      1 + ((toFmap cmp left).union (toFmap cmp right)).card := by
    rw [hmap, HolFiniteMapExact.card_updateEq, hunionNone]
    simp
  rw [sizeThm cmp tree ⟨hgood, hinvTree⟩, hcard,
    HolFiniteMapExact.card_union_disjoint _ _ hdisj,
    ← sizeThm cmp left ⟨hgood, hinvLeft⟩,
    ← sizeThm cmp right ⟨hgood, hinvRight⟩]
  omega

private theorem keyOrdered_of_union_gt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (root : κ)
    (left right tree : Map κ ν)
    (hleft : keyOrdered cmp root left .gt)
    (hright : keyOrdered cmp root right .gt)
    (hmap : toFmap cmp tree = (toFmap cmp left).union (toFmap cmp right)) :
    keyOrdered cmp root tree .gt := by
  apply (keyOrderedToFmap cmp root tree .gt hgood).mpr
  intro q hq
  rw [hmap, HolFiniteMapExact.lookup_union] at hq
  cases hl : (toFmap cmp left).lookup q with
  | some found =>
      exact (keyOrderedToFmap cmp root left .gt hgood).mp hleft q
        (by simp [hl])
  | none =>
      simp [hl] at hq
      exact (keyOrderedToFmap cmp root right .gt hgood).mp hright q hq

private theorem keyOrdered_of_union_lt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (root : κ)
    (left right tree : Map κ ν)
    (hleft : keyOrdered cmp root left .lt)
    (hright : keyOrdered cmp root right .lt)
    (hmap : toFmap cmp tree = (toFmap cmp left).union (toFmap cmp right)) :
    keyOrdered cmp root tree .lt := by
  apply (keyOrderedToFmap cmp root tree .lt hgood).mpr
  intro q hq
  rw [hmap, HolFiniteMapExact.lookup_union] at hq
  cases hl : (toFmap cmp left).lookup q with
  | some found =>
      exact (keyOrderedToFmap cmp root left .lt hgood).mp hleft q
        (by simp [hl])
  | none =>
      simp [hl] at hq
      exact (keyOrderedToFmap cmp root right .lt hgood).mp hright q hq

private theorem keyOrdered_of_union_update_gt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (root key : κ)
    (value : ν) (left right tree : Map κ ν)
    (hleft : keyOrdered cmp root left .gt)
    (hright : keyOrdered cmp root right .gt)
    (hkey : cmp root key = .gt)
    (hmap : toFmap cmp tree =
      ((toFmap cmp left).union (toFmap cmp right)).updateEq
        (keySet cmp key, value)) :
    keyOrdered cmp root tree .gt := by
  apply (keyOrderedToFmap cmp root tree .gt hgood).mpr
  intro q hq
  rw [hmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL] at hq
  by_cases hqk : q = keySet cmp key
  · subst hqk
    exact (keySetCmpThm cmp root key .gt hgood).mpr hkey
  · rw [ite_eq_right hqk] at hq
    rw [HolFiniteMapExact.lookup_union] at hq
    cases hl : (toFmap cmp left).lookup q with
    | some found =>
        exact (keyOrderedToFmap cmp root left .gt hgood).mp hleft q
          (by simp [hl])
    | none =>
        simp [hl] at hq
        exact (keyOrderedToFmap cmp root right .gt hgood).mp hright q hq

private theorem keyOrdered_of_union_update_lt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (root key : κ)
    (value : ν) (left right tree : Map κ ν)
    (hleft : keyOrdered cmp root left .lt)
    (hright : keyOrdered cmp root right .lt)
    (hkey : cmp root key = .lt)
    (hmap : toFmap cmp tree =
      ((toFmap cmp left).union (toFmap cmp right)).updateEq
        (keySet cmp key, value)) :
    keyOrdered cmp root tree .lt := by
  apply (keyOrderedToFmap cmp root tree .lt hgood).mpr
  intro q hq
  rw [hmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL] at hq
  by_cases hqk : q = keySet cmp key
  · subst hqk
    exact (keySetCmpThm cmp root key .lt hgood).mpr hkey
  · rw [ite_eq_right hqk] at hq
    rw [HolFiniteMapExact.lookup_union] at hq
    cases hl : (toFmap cmp left).lookup q with
    | some found =>
        exact (keyOrderedToFmap cmp root left .lt hgood).mp hleft q
          (by simp [hl])
    | none =>
        simp [hl] at hq
        exact (keyOrderedToFmap cmp root right .lt hgood).mp hright q hq

/-- HOL `link_thm`: `link` preserves the invariant and joins the two maps
with the root binding updated.  Length note: HOL is 100 lines (2271-2370),
Lean is 189 lines for linkThm plus the 260-line shared arithmetic/order/size
helper block above (449 lines total, about 4.5x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem linkThm {κ ν : Type} (key : κ) (value : ν) (left right : Map κ ν)
    (cmp : κ → κ → Ordering)
    (premise : goodCmp cmp ∧ invariant cmp left ∧ invariant cmp right ∧
      keyOrdered cmp key left .gt ∧ keyOrdered cmp key right .lt) :
    invariant cmp (link key value left right) ∧
      toFmap cmp (link key value left right) =
        ((toFmap cmp left).union (toFmap cmp right)).updateEq
          (keySet cmp key, value) := by
  classical
  obtain ⟨hgood, hinvL, hinvR, hkL, hkR⟩ := premise
  fun_induction link key value left right with
  | case1 r =>
      have hcond : ∀ k1 : Set κ, (toFmap cmp r).lookup k1 ≠ none →
          keySetCmp cmp key k1 .lt := by
        intro k1 hdef
        exact (keyOrderedToFmap cmp key r .lt hgood).mp hkR k1 hdef
      have hmin := insertMinThm r cmp key value ⟨hgood, hinvR, hcond⟩
      simpa only [toFmap, HolFiniteMapExact.union_empty_left] using hmin
  | case2 l _x =>
      have hcond : ∀ k1 : Set κ, (toFmap cmp l).lookup k1 ≠ none →
          keySetCmp cmp key k1 .gt := by
        intro k1 hdef
        exact (keyOrderedToFmap cmp key l .gt hgood).mp hkL k1 hdef
      have hmax := insertMaxThm l cmp key value ⟨hgood, hinvL, hcond⟩
      simpa only [toFmap, HolFiniteMapExact.union_empty_right] using hmax
  | case3 sizeL ky y ly ry sizeR kz z lz rz h ih =>
      rcases hinvL with ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      rcases hinvR with ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      rcases hkR with ⟨hkeyKzLt, hkeyLzLt, hkeyRzLt⟩
      have hLbinInv : invariant cmp (.bin sizeL ky y ly ry) :=
        ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      have hRbinInv : invariant cmp (.bin sizeR kz z lz rz) :=
        ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      have hih := ih hLbinInv hRil hkL hkeyLzLt
      rcases hih with ⟨hinvLink, hmapLink⟩
      have hsizeL : sizeL = 1 + size ly + size ry :=
        invariant_bin_size cmp hLbinInv
      have hsizeR : sizeR = 1 + size lz + size rz :=
        invariant_bin_size cmp hRbinInv
      have hkeyKzGt : cmp kz key = .gt := (hgood.2.2.1 kz key).mpr hkeyKzLt
      have hnewOrder : keyOrdered cmp kz (link key value (.bin sizeL ky y ly ry) lz) .gt :=
        keyOrdered_of_union_update_gt cmp hgood kz key value
          (.bin sizeL ky y ly ry) lz _
          (orderedGtTrans cmp hgood kz key (.bin sizeL ky y ly ry)
            hkeyKzGt hkL)
          hRlo hkeyKzGt hmapLink
      have hlinkSize := size_of_union_update_result cmp hgood key value
        (.bin sizeL ky y ly ry) lz (link key value (.bin sizeL ky y ly ry) lz)
        ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩ hRil hinvLink hkL hkeyLzLt hmapLink
      have hsizeLink : size (link key value (.bin sizeL ky y ly ry) lz) =
          sizeL + size lz + 1 := by
        simpa [size] using hlinkSize
      have hsizeLpos : 1 ≤ sizeL := by omega
      have hcondArith : delta * ((sizeL - 1) + 1) <
          size lz + (size rz + 1) := by
        rw [show (sizeL - 1) + 1 = sizeL by omega,
          show size lz + (size rz + 1) = 1 + size lz + size rz by omega,
          ← hsizeR]
        exact h
      have halmost : almostBalancedL
          (size (link key value (.bin sizeL ky y ly ry) lz)) (size rz) := by
        have hlem := linkBalancedLem1 (size lz) (size rz) (sizeL - 1)
          ⟨hRbal, hcondArith⟩
        rw [hsizeLink]
        convert hlem using 1
        omega
      have hbal := balanceLThm kz z _ rz cmp
        ⟨hgood, hnewOrder, hRro, halmost, hinvLink, hRir⟩
      constructor
      · exact hbal.1
      · rw [hbal.2, hmapLink]
        have hKzLeftNone : (toFmap cmp (.bin sizeL ky y ly ry)).lookup
            (keySet cmp kz) = none := by
          by_contra hdef
          have hgt := (keySetCmpThm cmp key kz .gt hgood).mp
            ((keyOrderedToFmap cmp key (.bin sizeL ky y ly ry) .gt hgood).mp
              hkL _ hdef)
          cases hgt.symm.trans hkeyKzLt
        have hKzAbsent : keySet cmp kz ∉
            (toFmap cmp (.bin sizeL ky y ly ry)).domain := by
          intro hmem
          simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hmem
          exact hmem hKzLeftNone
        have hkeyNeKz : keySet cmp key ≠ keySet cmp kz := by
          intro heq
          have hcmp := (keySetEq cmp key kz hgood).mp heq
          cases hcmp.symm.trans hkeyKzLt
        have hbinMapR : toFmap cmp (.bin sizeR kz z lz rz) =
            ((toFmap cmp lz).union (toFmap cmp rz)).updateEq
              (keySet cmp kz, z) := by
          simp [toFmap]
        rw [hbinMapR,
          HolFiniteMapExact.union_updateEq_left]
        rw [union_assoc]
        rw [HolFiniteMapExact.funionFupdate2, ite_eq_right hKzAbsent]
        exact updateEq_comm _ (keySet cmp key) value (keySet cmp kz) z
          hkeyNeKz
  | case4 sizeL ky y ly ry sizeR kz z lz rz h1 h ih =>
      rcases hinvL with ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      rcases hinvR with ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      rcases hkL with ⟨hkeyKyGt, hkeyLyGt, hkeyRyGt⟩
      have hLbinInv : invariant cmp (.bin sizeL ky y ly ry) :=
        ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      have hRbinInv : invariant cmp (.bin sizeR kz z lz rz) :=
        ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      have hih := ih hLir hRbinInv hkeyRyGt hkR
      rcases hih with ⟨hinvLink, hmapLink⟩
      have hsizeL : sizeL = 1 + size ly + size ry :=
        invariant_bin_size cmp hLbinInv
      have hsizeR : sizeR = 1 + size lz + size rz :=
        invariant_bin_size cmp hRbinInv
      have hkeyKyLt : cmp ky key = .lt := (hgood.2.2.1 key ky).mp hkeyKyGt
      have hnewOrder : keyOrdered cmp ky
          (link key value ry (.bin sizeR kz z lz rz)) .lt :=
        keyOrdered_of_union_update_lt cmp hgood ky key value
          ry (.bin sizeR kz z lz rz) _
          hLro
          (orderedLtTrans cmp hgood ky key (.bin sizeR kz z lz rz)
            hkeyKyLt hkR)
          hkeyKyLt hmapLink
      have hlinkSize := size_of_union_update_result cmp hgood key value
        ry (.bin sizeR kz z lz rz) (link key value ry (.bin sizeR kz z lz rz))
        hLir ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩ hinvLink
        hkeyRyGt hkR hmapLink
      have hsizeLink : size (link key value ry (.bin sizeR kz z lz rz)) =
          size ry + sizeR + 1 := by
        simpa [size] using hlinkSize
      have hsizeRpos : 1 ≤ sizeR := by omega
      have hcondArith' : balanced (size ly) (size ry) ∧
          ¬ (delta * (size ry + (size ly + 1)) < (sizeR - 1) + 1) ∧
          delta * ((sizeR - 1) + 1) < size ry + (size ly + 1) := by
        refine ⟨hLbal, ?_, ?_⟩
        · rw [show (sizeR - 1) + 1 = sizeR by omega,
            show size ry + (size ly + 1) = sizeL by omega]
          exact h1
        · rw [show (sizeR - 1) + 1 = sizeR by omega,
            show size ry + (size ly + 1) = sizeL by omega]
          exact h
      have halmost : almostBalancedR (size ly)
          (size (link key value ry (.bin sizeR kz z lz rz))) := by
        have hlem := linkBalancedLem2 (sizeR - 1) (size ry) (size ly)
          hcondArith'
        rw [hsizeLink]
        convert hlem using 1
        omega
      have hbal := balanceRThm ky y ly _ cmp
        ⟨hgood, hnewOrder, hLlo, halmost, hLil, hinvLink⟩
      constructor
      · exact hbal.1
      · rw [hbal.2, hmapLink]
        have hKeyLeftAbsent : keySet cmp key ∉
            (toFmap cmp ly).domain := by
          intro hmem
          simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hmem
          have hgt := (keySetCmpThm cmp key key .gt hgood).mp
            ((keyOrderedToFmap cmp key ly .gt hgood).mp hkeyLyGt _ hmem)
          cases hgt.symm.trans (hgood.1 key)
        have hkeyNeKy : keySet cmp key ≠ keySet cmp ky := by
          intro heq
          have hcmp := (keySetEq cmp key ky hgood).mp heq
          cases hcmp.symm.trans hkeyKyGt
        have hbinMapL : toFmap cmp (.bin sizeL ky y ly ry) =
            ((toFmap cmp ly).union (toFmap cmp ry)).updateEq
              (keySet cmp ky, y) := by
          simp [toFmap]
        rw [hbinMapL]
        rw [HolFiniteMapExact.funionFupdate2, ite_eq_right hKeyLeftAbsent]
        rw [HolFiniteMapExact.union_updateEq_left]
        rw [union_assoc]
        exact updateEq_comm _ (keySet cmp key) value (keySet cmp ky) y
          hkeyNeKy
  | case5 sizeL ky y ly ry sizeR kz z lz rz h1 h =>
      have hsizeL : sizeL = 1 + size ly + size ry :=
        invariant_bin_size cmp hinvL
      have hsizeR : sizeR = 1 + size lz + size rz :=
        invariant_bin_size cmp hinvR
      have hbal : balanced (size (.bin sizeL ky y ly ry))
          (size (.bin sizeR kz z lz rz)) := by
        simpa only [size] using balanced_of_not_delta_lt sizeL sizeR h1 h
      have hbin := binCorrect key value (.bin sizeL ky y ly ry)
        (.bin sizeR kz z lz rz) cmp hinvL hinvR hkL hkR hbal
      simpa only [toFmap] using hbin

/-- HOL `link2_thm`: `link2` preserves the invariant and represents the
left-biased union of the two input maps.  Length note: HOL is 67 lines
(2372-2438), Lean is 169 lines for link2Thm plus the 260-line shared
arithmetic/order/size helper block above (429 lines total, about 6.4x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link2_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])
  (total_function_inhabitants := [κ, ν])]
theorem link2Thm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (left right : Map κ ν) (cmp : κ → κ → Ordering) (key : κ)
    (premise : goodCmp cmp ∧ invariant cmp left ∧ invariant cmp right ∧
      keyOrdered cmp key left .gt ∧ keyOrdered cmp key right .lt) :
    invariant cmp (link2 left right) ∧
      toFmap cmp (link2 left right) =
        (toFmap cmp left).union (toFmap cmp right) := by
  classical
  obtain ⟨hgood, hinvL, hinvR, hkL, hkR⟩ := premise
  fun_induction link2 left right with
  | case1 l =>
      constructor
      · exact hinvL
      · simp only [toFmap, HolFiniteMapExact.union_empty_right]
  | case2 r _x =>
      constructor
      · exact hinvR
      · simp only [toFmap, HolFiniteMapExact.union_empty_left]
  | case3 sizeL kx x lx rx sizeR ky y ly ry h ih =>
      rcases hinvL with ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      rcases hinvR with ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      rcases hkR with ⟨hkeyKyLt, hkeyLyLt, hkeyRyLt⟩
      have hLbinInv : invariant cmp (.bin sizeL kx x lx rx) :=
        ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      have hRbinInv : invariant cmp (.bin sizeR ky y ly ry) :=
        ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      have hih := ih hLbinInv hRil hkL hkeyLyLt
      rcases hih with ⟨hinvLink, hmapLink⟩
      have hsizeL : sizeL = 1 + size lx + size rx :=
        invariant_bin_size cmp hLbinInv
      have hsizeR : sizeR = 1 + size ly + size ry :=
        invariant_bin_size cmp hRbinInv
      have hkeyKyGt : cmp ky key = .gt := (hgood.2.2.1 ky key).mpr hkeyKyLt
      have hnewOrder : keyOrdered cmp ky (link2 (.bin sizeL kx x lx rx) ly) .gt :=
        keyOrdered_of_union_gt cmp hgood ky
          (.bin sizeL kx x lx rx) ly _
          (orderedGtTrans cmp hgood ky key (.bin sizeL kx x lx rx)
            hkeyKyGt hkL)
          hRlo hmapLink
      have hlinkSize := size_of_union_result cmp hgood key
        (.bin sizeL kx x lx rx) ly (link2 (.bin sizeL kx x lx rx) ly)
        ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩ hRil hinvLink
        hkL hkeyLyLt hmapLink
      have hsizeLink : size (link2 (.bin sizeL kx x lx rx) ly) =
          sizeL + size ly := by
        simpa [size] using hlinkSize
      have hcondArith : balanced (size lx) (size rx) ∧
          balanced (size ly) (size ry) ∧
          delta * (size rx + size lx + 1) < size ly + size ry + 1 := by
        refine ⟨hLbal, hRbal, ?_⟩
        rw [show size rx + size lx + 1 = sizeL by omega,
          show size ly + size ry + 1 = sizeR by omega]
        exact h
      have halmost : almostBalancedL
          (size (link2 (.bin sizeL kx x lx rx) ly)) (size ry) := by
        have hlem := link2BalancedLem (size lx) (size rx) (size ly) (size ry)
          hcondArith
        rw [hsizeLink]
        convert hlem using 1
        omega
      have hbal := balanceLThm ky y _ ry cmp
        ⟨hgood, hnewOrder, hRro, halmost, hinvLink, hRir⟩
      constructor
      · exact hbal.1
      · rw [hbal.2, hmapLink]
        have hKyAbsent : keySet cmp ky ∉
            (toFmap cmp (.bin sizeL kx x lx rx)).domain := by
          intro hmem
          simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hmem
          have hgt := (keySetCmpThm cmp key ky .gt hgood).mp
            ((keyOrderedToFmap cmp key (.bin sizeL kx x lx rx) .gt hgood).mp
              hkL _ hmem)
          cases hgt.symm.trans hkeyKyLt
        have hbinMapR : toFmap cmp (.bin sizeR ky y ly ry) =
            ((toFmap cmp ly).union (toFmap cmp ry)).updateEq
              (keySet cmp ky, y) := by
          simp [toFmap]
        rw [hbinMapR, HolFiniteMapExact.funionFupdate2,
          ite_eq_right hKyAbsent]
        rw [← union_assoc]
  | case4 sizeL kx x lx rx sizeR ky y ly ry h1 h ih =>
      rcases hinvL with ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      rcases hinvR with ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      rcases hkL with ⟨hkeyKxGt, hkeyLxGt, hkeyRxGt⟩
      have hLbinInv : invariant cmp (.bin sizeL kx x lx rx) :=
        ⟨hsL, hLlo, hLro, hLbal, hLil, hLir⟩
      have hRbinInv : invariant cmp (.bin sizeR ky y ly ry) :=
        ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩
      have hih := ih hLir hRbinInv hkeyRxGt hkR
      rcases hih with ⟨hinvLink, hmapLink⟩
      have hsizeL : sizeL = 1 + size lx + size rx :=
        invariant_bin_size cmp hLbinInv
      have hsizeR : sizeR = 1 + size ly + size ry :=
        invariant_bin_size cmp hRbinInv
      have hkeyKxLt : cmp kx key = .lt := (hgood.2.2.1 key kx).mp hkeyKxGt
      have hnewOrder : keyOrdered cmp kx
          (link2 rx (.bin sizeR ky y ly ry)) .lt :=
        keyOrdered_of_union_lt cmp hgood kx
          rx (.bin sizeR ky y ly ry) _
          hLro
          (orderedLtTrans cmp hgood kx key (.bin sizeR ky y ly ry)
            hkeyKxLt hkR)
          hmapLink
      have hlinkSize := size_of_union_result cmp hgood key
        rx (.bin sizeR ky y ly ry) (link2 rx (.bin sizeR ky y ly ry))
        hLir ⟨hsR, hRlo, hRro, hRbal, hRil, hRir⟩ hinvLink
        hkeyRxGt hkR hmapLink
      have hsizeLink : size (link2 rx (.bin sizeR ky y ly ry)) =
          size rx + sizeR := by
        simpa [size] using hlinkSize
      have hcondArith : balanced (size lx) (size rx) ∧
          balanced (size ly) (size ry) ∧
          ¬ (delta * (size rx + size lx + 1) < size ly + size ry + 1) ∧
          delta * (size ly + size ry + 1) < size rx + size lx + 1 := by
        refine ⟨hLbal, hRbal, ?_, ?_⟩
        · rw [show size rx + size lx + 1 = sizeL by omega,
            show size ly + size ry + 1 = sizeR by omega]
          exact h1
        · rw [show size ly + size ry + 1 = sizeR by omega,
            show size rx + size lx + 1 = sizeL by omega]
          exact h
      have halmost : almostBalancedR (size lx)
          (size (link2 rx (.bin sizeR ky y ly ry))) := by
        have hlem := link2BalancedLem2 (size lx) (size rx) (size ly) (size ry)
          hcondArith
        rw [hsizeLink]
        convert hlem using 1
        omega
      have hbal := balanceRThm kx x lx _ cmp
        ⟨hgood, hnewOrder, hLlo, halmost, hLil, hinvLink⟩
      constructor
      · exact hbal.1
      · rw [hbal.2, hmapLink]
        have hbinMapL : toFmap cmp (.bin sizeL kx x lx rx) =
            ((toFmap cmp lx).union (toFmap cmp rx)).updateEq
              (keySet cmp kx, x) := by
          simp [toFmap]
        rw [hbinMapL]
        rw [HolFiniteMapExact.union_updateEq_left]
        rw [union_assoc]
  | case5 sizeL kx x lx rx sizeR ky y ly ry h1 h =>
      have hbal : balanced (size (.bin sizeL kx x lx rx))
          (size (.bin sizeR ky y ly ry)) := by
        simpa only [size] using
          balanced_of_not_delta_lt sizeL sizeR h1 h
      have hsep : ∀ ks ks' : Set κ,
          (toFmap cmp (.bin sizeL kx x lx rx)).lookup ks ≠ none ∧
              (toFmap cmp (.bin sizeR ky y ly ry)).lookup ks' ≠ none →
            keySetCmp2 cmp ks ks' .lt := by
        intro ks ks' ⟨hks, hks'⟩ a b ⟨ha, hb⟩
        have hka := (keyOrderedToFmap cmp key
          (.bin sizeL kx x lx rx) .gt hgood).mp hkL ks hks a ha
        have hkb := (keyOrderedToFmap cmp key
          (.bin sizeR ky y ly ry) .lt hgood).mp hkR ks' hks' b hb
        have hak : cmp a key = .lt := (hgood.2.2.1 key a).mp hka
        exact hgood.2.2.2.2.2.2 a key b ⟨hak, hkb⟩
      have hglue := glueThm (.bin sizeL kx x lx rx)
        (.bin sizeR ky y ly ry) cmp ⟨hgood, hinvL, hinvR, hsep, hbal⟩
      simpa only [toFmap] using hglue

end Flapjack.Misc.BalancedMap
