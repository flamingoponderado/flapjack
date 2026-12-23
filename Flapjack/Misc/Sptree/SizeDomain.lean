module

public import Flapjack.Misc.Sptree.FromList.Domain
public import Flapjack.Misc.Sptree.DomainFinite
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Disjoint

@[expose] public section

/-!
`size_domain`: a sparse tree's stored-value count is the cardinality of its
domain, from `hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Flapjack infrastructure: the left affine key map of a `BN`/`BS` node is
injective, so it preserves cardinalities. -/
private theorem ncard_affine_even (s : Set Nat) :
    Set.ncard ((fun n => 2 * n + 2) '' s) = Set.ncard s := by
  apply Set.ncard_image_of_injective
  intro a b h
  beta_reduce at h
  omega

/-- Flapjack infrastructure: the right affine key map of a `BN`/`BS` node is
injective, so it preserves cardinalities. -/
private theorem ncard_affine_odd (s : Set Nat) :
    Set.ncard ((fun n => 2 * n + 1) '' s) = Set.ncard s := by
  apply Set.ncard_image_of_injective
  intro a b h
  beta_reduce at h
  omega

/-- Exact HOL `size_domain` (`sptreeScript.sml:688-709`): the size of a sparse
tree is the cardinality of its key domain. HOL proves it in one line with
`Induct \\ fs [size_def, domain_def, CARD_INSERT, FINITE_domain]`; the port has
to build the cardinality side explicitly (finiteness of the domain, injectivity
of the affine key maps, disjointness of even and odd keys), so the proof is well
over the 2x budget and is disclosed here and in the manifest. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "size_domain"]
theorem sptSize_domain {α : Type} (t : Spt α) :
    sptSize t = Set.ncard (Set.ofPred (sptDomain t)) := by
  induction t with
  | ln =>
      rw [sptDomain_def.1]
      simp
  | ls v =>
      rw [sptDomain_def.2.1]
      simp
  | bn l r ihl ihr =>
      have hdisjoint : Disjoint
          ((fun n => 2 * n + 2) '' Set.ofPred (sptDomain l))
          ((fun n => 2 * n + 1) '' Set.ofPred (sptDomain r)) := by
        rw [Set.disjoint_left]
        intro k hleft hright
        obtain ⟨m, _, hm⟩ := hleft
        obtain ⟨n, _, hn⟩ := hright
        beta_reduce at hm hn
        omega
      rw [sptSize_bn, sptDomain_def.2.2.1]
      change sptSize l + sptSize r = Set.ncard
        ((fun n => 2 * n + 2) '' Set.ofPred (sptDomain l) ∪
          (fun n => 2 * n + 1) '' Set.ofPred (sptDomain r))
      rw [Set.ncard_union_eq hdisjoint
          (Set.Finite.image (fun n => 2 * n + 2) (sptDomain_finite l))
          (Set.Finite.image (fun n => 2 * n + 1) (sptDomain_finite r)),
        ncard_affine_even (Set.ofPred (sptDomain l)),
        ncard_affine_odd (Set.ofPred (sptDomain r)), ihl, ihr]
  | bs l v r ihl ihr =>
      have hdisjointRight : Disjoint
          ({0} ∪ (fun n => 2 * n + 2) '' Set.ofPred (sptDomain l))
          ((fun n => 2 * n + 1) '' Set.ofPred (sptDomain r)) := by
        rw [Set.disjoint_left]
        intro k hleft hright
        obtain ⟨n, _, hn⟩ := hright
        beta_reduce at hn
        rcases hleft with hzero | ⟨m, _, hm⟩
        · simp only [Set.mem_singleton_iff] at hzero
          omega
        · beta_reduce at hm
          omega
      have hzero : (0 : Nat) ∉ (fun n => 2 * n + 2) '' Set.ofPred (sptDomain l) := by
        intro hmem
        obtain ⟨m, _, hm⟩ := hmem
        beta_reduce at hm
        omega
      have hfiniteLeft :
          ({0} ∪ (fun n => 2 * n + 2) '' Set.ofPred (sptDomain l)).Finite :=
        (Set.finite_singleton 0).union
          (Set.Finite.image (fun n => 2 * n + 2) (sptDomain_finite l))
      rw [sptSize_bs, sptDomain_def.2.2.2]
      change sptSize l + sptSize r + 1 = Set.ncard
        ({0} ∪ (fun n => 2 * n + 2) '' Set.ofPred (sptDomain l) ∪
          (fun n => 2 * n + 1) '' Set.ofPred (sptDomain r))
      rw [Set.ncard_union_eq hdisjointRight hfiniteLeft
          (Set.Finite.image (fun n => 2 * n + 1) (sptDomain_finite r)),
        Set.singleton_union,
        Set.ncard_insert_of_notMem hzero
          (Set.Finite.image (fun n => 2 * n + 2) (sptDomain_finite l)),
        ncard_affine_even (Set.ofPred (sptDomain l)),
        ncard_affine_odd (Set.ofPred (sptDomain r)), ihl, ihr]
      omega

end Flapjack
