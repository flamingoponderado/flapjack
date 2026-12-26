module

public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.Misc.ListEl

@[expose] public section

/-!
# Exact finite-map ports of the remaining `pan_commonProps` zip lemmas

`fm_empty_zip_alist` and `fm_empty_zip_flookup` state their maps with the
constant HOL `FEMPTY` carrier. Their Lean ports use the reviewed constant
`HolFiniteMapExact.empty`, and their lookup-level proofs reuse the canonical
`ALOOKUP`/`FUPDATE_LIST_HOL` correspondence from the association-list modules.
-/

namespace Flapjack

/-- Canonical constant-empty-carrier witness for the exact
    `fm_empty_zip_alist` statement. -/
theorem holFmapAsFiniteSupportEmptyWitness_fmEmptyZipAlistExactHOL
    {α β : Type} :
    (HolFiniteMapExact.empty : HolFiniteMapExact α β).lookup =
      (fun _ => (none : Option β)) := by
  funext key
  rfl

/-- Exact port of HOL `pan_commonProps$fm_empty_zip_alist`
    (`pan_commonPropsScript.sml:426-446`) over the reviewed constant
    `HolFiniteMapExact.empty` carrier. The typed capture gives
    `∀(xs :α list) (ys :β list). LENGTH xs = LENGTH ys ∧ ALL_DISTINCT xs ⇒
    (FEMPTY :α |-> β) |++ ZIP (xs,ys) = alist_to_fmap (ZIP (xs,ys))`.
    `FEMPTY` is the reviewed constant empty carrier, recorded by
    `fmap_as_finite_support_empty`; `|++` is `updateListEq`, and
    `alist_to_fmap` is the tagged `alistToFmap`. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_empty_zip_alist"
  (fmap_as_finite_support_empty)]
theorem fmEmptyZipAlistExactHOL {α β : Type} [DecidableEq α]
    (xs : List α) (ys : List β)
    (h : xs.length = ys.length ∧ xs.Nodup) :
    (HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq (xs.zip ys) =
      HolFiniteMapExact.alistToFmap (xs.zip ys) := by
  obtain ⟨hlen, hnodup⟩ := h
  rw [HolFiniteMapExact.fupdateListAlistToFmap]
  have hfst : ((xs.zip ys).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (Nat.le_of_eq hlen)]
    exact hnodup
  rw [HolFiniteMapExact.alistToFmapReverseNodup (xs.zip ys) hfst]
  exact HolFiniteMapExact.union_empty_right _

/-- Canonical constant-empty-carrier witness for the exact
    `fm_empty_zip_flookup` statement. -/
theorem holFmapAsFiniteSupportEmptyWitness_fmEmptyZipFlookupExactHOL
    {α β : Type} :
    (HolFiniteMapExact.empty : HolFiniteMapExact α β).lookup =
      (fun _ => (none : Option β)) := by
  funext key
  rfl

/-- Exact port of HOL `pan_commonProps$fm_empty_zip_flookup`
    (`pan_commonPropsScript.sml:448-477`) over the reviewed constant
    `HolFiniteMapExact.empty` carrier. The typed capture gives
    `∀(xs :α list) (ys :β list) (x :α) (y :β).
    LENGTH xs = LENGTH ys ∧ ALL_DISTINCT xs ∧
    FLOOKUP ((FEMPTY :α |-> β) |++ ZIP (xs,ys)) x = SOME y ⇒
    ∃(n :num). n < LENGTH xs ∧ (ZIP (xs,ys))❲n❳ = (x,y)`.
    The statement keeps the single conjunctive premise, renders `FEMPTY`
    with `HolFiniteMapExact.empty` (qualifier
    `fmap_as_finite_support_empty`), `|++` as `updateListEq`, `FLOOKUP` as
    `.lookup`, and `EL` as the reviewed total `holEl`; the `Nonempty`
    instances on `α` and `β` exist only for `holEl` and are recorded with
    `total_function_inhabitants`. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_empty_zip_flookup"
  (fmap_as_finite_support_empty) (total_function_inhabitants := [α, β])]
theorem fmEmptyZipFlookupExactHOL {α β : Type} [DecidableEq α]
    [Nonempty α] [Nonempty β]
    (xs : List α) (ys : List β) (x : α) (y : β)
    (h : xs.length = ys.length ∧ xs.Nodup ∧
      ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq
        (xs.zip ys)).lookup x = some y) :
    ∃ n, n < xs.length ∧ holEl n (xs.zip ys) = (x, y) := by
  obtain ⟨hlen, _hnodup, hlookup⟩ := h
  have hraw : FUPDATE_LIST_HOL
      (HolFiniteMapExact.empty : HolFiniteMapExact α β).lookup
      (xs.zip ys) x = some y := hlookup
  rw [HolFiniteMapExact.fupdateListHOL_lookup_some] at hraw
  rcases hraw with hrev | ⟨_, hempty⟩
  · have hmemRev := holALookup_member (xs.zip ys).reverse x y hrev
    have hmem : (x, y) ∈ xs.zip ys := List.mem_reverse.mp hmemRev
    obtain ⟨i, hi, _hj, hleft, hright⟩ :=
      mem_zip_getElem xs ys (x, y) hmem
    have hbound : i < (xs.zip ys).length := by
      rw [List.length_zip]
      refine Nat.lt_min.mpr ⟨hi, ?_⟩
      rw [← hlen]
      exact hi
    refine ⟨i, hi, ?_⟩
    rw [holEl_eq_getElem i (xs.zip ys) hbound, List.getElem_zip]
    exact Prod.ext hleft hright
  · simp [HolFiniteMapExact.empty] at hempty

/-- Canonical standalone-map witness for the
    `FUPDATE_LIST_APPLY_NOT_MEM_ZIP` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fupdateListApplyNotMemZip_f
    {α β : Type} (f : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup f) f.finiteSupport = f := by
  cases f
  rfl

/-- Original local HOL `FUPDATE_LIST_APPLY_NOT_MEM_ZIP`
    (`pan_commonPropsScript.sml:338`): updating with a zipped list whose first
    component contains no `k` leaves the map's lookup at `k` unchanged. The
    typed capture `FUPDATE_LIST_APPLY_NOT_MEM_ZIP_typed` in
    `pan_common_props_finite_map_probe.out` gives
    `∀(l1 :α list) (l2 :β list) (f :α |-> β) (k :α).
    LENGTH l1 = LENGTH l2 ∧ ¬MEM k l1 ⇒ (f |++ ZIP (l1,l2))⟨k⟩ = f⟨k⟩`.
    The Lean statement keeps binder order l1, l2, f, k and the single
    conjunctive premise, renders `|++` as `updateListEq` and `FAPPLY` as
    `.lookup`, and uses the canonical `HolFiniteMapExact` carrier for `f`. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml"
  "FUPDATE_LIST_APPLY_NOT_MEM_ZIP"
  (fmap_as_finite_support_parameters := [f])]
theorem fupdateListApplyNotMemZip {α β : Type} [DecidableEq α]
    (l1 : List α) (l2 : List β) (f : HolFiniteMapExact α β) (k : α)
    (h : l1.length = l2.length ∧ k ∉ l1) :
    (f.updateListEq (l1.zip l2)).lookup k = f.lookup k := by
  obtain ⟨hlen, hnotmem⟩ := h
  have hkeys : (l1.zip l2).map Prod.fst = l1 :=
    List.map_fst_zip (Nat.le_of_eq hlen)
  have hnotzip : k ∉ (l1.zip l2).map Prod.fst := by
    rw [hkeys]
    exact hnotmem
  exact FLOOKUP_FUPDATE_LIST_HOL_not_mem f.lookup (l1.zip l2) k hnotzip

end Flapjack
