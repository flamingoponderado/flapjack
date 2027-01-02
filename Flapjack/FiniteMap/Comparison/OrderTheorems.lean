module

public import Flapjack.FiniteMap.Comparison
public import Flapjack.Misc.PairCmp
public import Flapjack.Basis.Pure.MlList.Collate
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# Ordering comparison laws

Counterparts of `list_cmp_good`, `pair_cmp_good` and
`list_cmp_equal_list_rel` from
`HOL/src/finite_maps/comparisonScript.sml:177-211,432-440`.
HOL `LIST_REL` is `List.Forall₂` and `Equal` is `Ordering.eq`.
-/

namespace Flapjack.FiniteMap.Comparison

open Flapjack

/-- HOL `list_cmp_equal_list_rel`: lexicographic comparison is `Equal` exactly
on pointwise comparator-equivalent lists.  Length note: HOL is 11 lines
(432-442); Lean is 18 lines (about 1.6x, under 2x). -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "list_cmp_equal_list_rel"]
theorem listCmpEqualListRel {α β : Type} (cmp : α → β → Ordering)
    (l1 : List α) (l2 : List β) :
    Flapjack.Basis.Pure.MlList.listCompare cmp l1 l2 = .eq ↔
      List.Forall₂ (fun x y => cmp x y = .eq) l1 l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp [Flapjack.Basis.Pure.MlList.listCompare]
    | cons y ys => simp [Flapjack.Basis.Pure.MlList.listCompare]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [Flapjack.Basis.Pure.MlList.listCompare]
    | cons y ys =>
      simp only [Flapjack.Basis.Pure.MlList.listCompare]
      cases hc : cmp x y with
      | lt => simp [hc]
      | gt => simp [hc]
      | eq => simp [hc, ih]

/-- HOL `list_cmp_good`: a good comparator lifts to lexicographic lists.
Length note: HOL is 15 lines (177-191); Lean is 204 lines (about 13.6x,
disclosed over 2x). -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "list_cmp_good"]
theorem listCmpGood {α : Type} (cmp : α → α → Ordering) (h : goodCmp cmp) :
    goodCmp (Flapjack.Basis.Pure.MlList.listCompare cmp) := by
  rcases h with ⟨hrefl, hsym, hswap, heqLt, hltEq, heqEq, hltLt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp [Flapjack.Basis.Pure.MlList.listCompare, hrefl x, ih]
  · intro l1 l2 h12
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
    | cons x xs ih =>
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases hc : cmp x y with
        | lt => simp [Flapjack.Basis.Pure.MlList.listCompare, hc] at h12
        | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hc] at h12
        | eq =>
          have htail : Flapjack.Basis.Pure.MlList.listCompare cmp xs ys = .eq := by
            simpa [Flapjack.Basis.Pure.MlList.listCompare, hc] using h12
          have hyx : cmp y x = .eq := hsym x y hc
          have hrec := ih ys htail
          simp [Flapjack.Basis.Pure.MlList.listCompare, hyx, hrec]
  · intro l1 l2
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare]
      | cons y ys => simp [Flapjack.Basis.Pure.MlList.listCompare]
    | cons x xs ih =>
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare]
      | cons y ys =>
        cases hc : cmp x y with
        | lt =>
          have hyx : cmp y x = .gt := (hswap y x).mpr hc
          simp [Flapjack.Basis.Pure.MlList.listCompare, hc, hyx]
        | gt =>
          have hyx : cmp y x = .lt := (hswap x y).mp hc
          simp [Flapjack.Basis.Pure.MlList.listCompare, hc, hyx]
        | eq =>
          have hyx : cmp y x = .eq := hsym x y hc
          simp [Flapjack.Basis.Pure.MlList.listCompare, hc, hyx, ih ys]
  · intro l1
    induction l1 with
    | nil =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs => simp [Flapjack.Basis.Pure.MlList.listCompare]
      | cons y ys => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
    | cons x xs ih =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs =>
          cases hxy : cmp x y with
          | lt => simp [Flapjack.Basis.Pure.MlList.listCompare, hxy] at h12
          | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hxy] at h12
          | eq =>
            have hxys : Flapjack.Basis.Pure.MlList.listCompare cmp xs ys = .eq := by
              simpa [Flapjack.Basis.Pure.MlList.listCompare, hxy] using h12
            cases hyz : cmp y z with
            | lt =>
              have hxz : cmp x z = .lt := heqLt x y z ⟨hxy, hyz⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz]
            | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | eq =>
              have hxz : cmp x z = .eq := heqEq x y z ⟨hxy, hyz⟩
              have hyzs : Flapjack.Basis.Pure.MlList.listCompare cmp ys zs = .lt := by
                simpa [Flapjack.Basis.Pure.MlList.listCompare, hyz] using h23
              have hxzs := ih ys zs ⟨hxys, hyzs⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz, hxzs]
  · intro l1
    induction l1 with
    | nil =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs => simp [Flapjack.Basis.Pure.MlList.listCompare]
    | cons x xs ih =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs =>
          cases hxy : cmp x y with
          | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hxy] at h12
          | lt =>
            cases hyz : cmp y z with
            | eq =>
              have hxz : cmp x z = .lt := hltEq x y z ⟨hxy, hyz⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz]
            | lt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
          | eq =>
            have hxys : Flapjack.Basis.Pure.MlList.listCompare cmp xs ys = .lt := by
              simpa [Flapjack.Basis.Pure.MlList.listCompare, hxy] using h12
            cases hyz : cmp y z with
            | lt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | eq =>
              have hxz : cmp x z = .eq := heqEq x y z ⟨hxy, hyz⟩
              have hyzs : Flapjack.Basis.Pure.MlList.listCompare cmp ys zs = .eq := by
                simpa [Flapjack.Basis.Pure.MlList.listCompare, hyz] using h23
              have hxzs := ih ys zs ⟨hxys, hyzs⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz, hxzs]
  · intro l1
    induction l1 with
    | nil =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare]
        | cons z zs => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
      | cons y ys => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
    | cons x xs ih =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs =>
          cases hxy : cmp x y with
          | lt => simp [Flapjack.Basis.Pure.MlList.listCompare, hxy] at h12
          | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hxy] at h12
          | eq =>
            have hxys : Flapjack.Basis.Pure.MlList.listCompare cmp xs ys = .eq := by
              simpa [Flapjack.Basis.Pure.MlList.listCompare, hxy] using h12
            cases hyz : cmp y z with
            | lt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | eq =>
              have hxz : cmp x z = .eq := heqEq x y z ⟨hxy, hyz⟩
              have hyzs : Flapjack.Basis.Pure.MlList.listCompare cmp ys zs = .eq := by
                simpa [Flapjack.Basis.Pure.MlList.listCompare, hyz] using h23
              have hxzs := ih ys zs ⟨hxys, hyzs⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz, hxzs]
  · intro l1
    induction l1 with
    | nil =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs => simp [Flapjack.Basis.Pure.MlList.listCompare]
    | cons x xs ih =>
      intro l2 l3 h
      rcases h with ⟨h12, h23⟩
      cases l2 with
      | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h12
      | cons y ys =>
        cases l3 with
        | nil => simp [Flapjack.Basis.Pure.MlList.listCompare] at h23
        | cons z zs =>
          cases hxy : cmp x y with
          | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hxy] at h12
          | lt =>
            cases hyz : cmp y z with
            | lt =>
              have hxz : cmp x z = .lt := hltLt x y z ⟨hxy, hyz⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz]
            | eq =>
              have hxz : cmp x z = .lt := hltEq x y z ⟨hxy, hyz⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz]
            | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
          | eq =>
            have hxys : Flapjack.Basis.Pure.MlList.listCompare cmp xs ys = .lt := by
              simpa [Flapjack.Basis.Pure.MlList.listCompare, hxy] using h12
            cases hyz : cmp y z with
            | lt =>
              have hxz : cmp x z = .lt := heqLt x y z ⟨hxy, hyz⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz]
            | gt => simp [Flapjack.Basis.Pure.MlList.listCompare, hyz] at h23
            | eq =>
              have hxz : cmp x z = .eq := heqEq x y z ⟨hxy, hyz⟩
              have hyzs : Flapjack.Basis.Pure.MlList.listCompare cmp ys zs = .lt := by
                simpa [Flapjack.Basis.Pure.MlList.listCompare, hyz] using h23
              have hxzs := ih ys zs ⟨hxys, hyzs⟩
              simp [Flapjack.Basis.Pure.MlList.listCompare, hxz, hxzs]

/-- HOL `pair_cmp_good`: the lexicographic pair comparator of two good
comparators is good.  Length note: HOL is 15 lines (193-207); Lean is 145 lines
(about 9.7x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/comparisonScript.sml" "pair_cmp_good"]
theorem pairCmpGood {α β : Type} (cmp1 : α → α → Ordering)
    (cmp2 : β → β → Ordering) (h : goodCmp cmp1 ∧ goodCmp cmp2) :
    goodCmp (pairCmp cmp1 cmp2) := by
  rcases h with ⟨h1, h2⟩
  rcases h1 with ⟨h1refl, h1sym, h1swap, h1eqLt, h1ltEq, h1eqEq, h1ltLt⟩
  rcases h2 with ⟨h2refl, h2sym, h2swap, h2eqLt, h2ltEq, h2eqEq, h2ltLt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨a, b⟩ := p
    simp [pairCmp, h1refl a, h2refl b]
  · intro p q hpq
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    by_cases hc : cmp1 a c = .eq
    · have hcd : cmp2 b d = .eq := by
        simpa [pairCmp, hc] using hpq
      have hdc : cmp2 d b = .eq := h2sym b d hcd
      have hca : cmp1 c a = .eq := h1sym a c hc
      simp [pairCmp, hca, hdc]
    · have hcontra : cmp1 a c = .eq := by
        simpa only [pairCmp, ite_eq_right hc] using hpq
      exact absurd hcontra hc
  · intro p q
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    by_cases hc : cmp1 a c = .eq
    · have hca : cmp1 c a = .eq := h1sym a c hc
      simpa [pairCmp, hc, hca] using h2swap b d
    · by_cases hlt : cmp1 a c = .lt
      · have hgt : cmp1 c a = .gt := (h1swap c a).mpr hlt
        simp [pairCmp, hlt, hgt]
      · have hgt : cmp1 a c = .gt := by
          cases hx : cmp1 a c with
          | lt => exact absurd hx hlt
          | eq => exact absurd hx hc
          | gt => rfl
        have hclt : cmp1 c a = .lt := (h1swap a c).mp hgt
        simp [pairCmp, hgt, hclt]
  · intro p q r h
    obtain ⟨hpq, hqr⟩ := h
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    obtain ⟨e, f⟩ := r
    cases hac : cmp1 a c with
    | lt => simp [pairCmp, hac] at hpq
    | gt => simp [pairCmp, hac] at hpq
    | eq =>
      have hbd : cmp2 b d = .eq := by
        simpa [pairCmp, hac] using hpq
      cases hce : cmp1 c e with
      | eq =>
        have hdf : cmp2 d f = .lt := by
          simpa [pairCmp, hce] using hqr
        have hae : cmp1 a e = .eq := h1eqEq a c e ⟨hac, hce⟩
        have hbf : cmp2 b f = .lt := h2eqLt b d f ⟨hbd, hdf⟩
        simp [pairCmp, hae, hbf]
      | lt =>
        have hae : cmp1 a e = .lt := h1eqLt a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | gt => simp [pairCmp, hce] at hqr
  · intro p q r h
    obtain ⟨hpq, hqr⟩ := h
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    obtain ⟨e, f⟩ := r
    cases hac : cmp1 a c with
    | gt => simp [pairCmp, hac] at hpq
    | eq =>
      have hxys : pairCmp cmp1 cmp2 (a, b) (c, d) = .lt := hpq
      have hcd : cmp2 b d = .lt := by
        simpa [pairCmp, hac] using hpq
      cases hce : cmp1 c e with
      | eq =>
        have hdf : cmp2 d f = .eq := by
          simpa [pairCmp, hce] using hqr
        have hae : cmp1 a e = .eq := h1eqEq a c e ⟨hac, hce⟩
        have hbf : cmp2 b f = .lt := h2ltEq b d f ⟨hcd, hdf⟩
        simp [pairCmp, hae, hbf]
      | lt =>
        have hae : cmp1 a e = .lt := h1eqLt a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | gt => simp [pairCmp, hce] at hqr
    | lt =>
      cases hce : cmp1 c e with
      | eq =>
        have hdf : cmp2 d f = .eq := by
          simpa [pairCmp, hce] using hqr
        have hae : cmp1 a e = .lt := h1ltEq a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | lt =>
        have hae : cmp1 a e = .lt := h1ltLt a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | gt => simp [pairCmp, hce] at hqr
  · intro p q r h
    obtain ⟨hpq, hqr⟩ := h
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    obtain ⟨e, f⟩ := r
    cases hac : cmp1 a c with
    | lt => simp [pairCmp, hac] at hpq
    | gt => simp [pairCmp, hac] at hpq
    | eq =>
      have hbd : cmp2 b d = .eq := by
        simpa [pairCmp, hac] using hpq
      cases hce : cmp1 c e with
      | eq =>
        have hdf : cmp2 d f = .eq := by
          simpa [pairCmp, hce] using hqr
        have hae : cmp1 a e = .eq := h1eqEq a c e ⟨hac, hce⟩
        have hbf : cmp2 b f = .eq := h2eqEq b d f ⟨hbd, hdf⟩
        simp [pairCmp, hae, hbf]
      | lt => simp [pairCmp, hce] at hqr
      | gt => simp [pairCmp, hce] at hqr
  · intro p q r h
    obtain ⟨hpq, hqr⟩ := h
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    obtain ⟨e, f⟩ := r
    cases hac : cmp1 a c with
    | gt => simp [pairCmp, hac] at hpq
    | eq =>
      have hbd : cmp2 b d = .lt := by
        simpa [pairCmp, hac] using hpq
      cases hce : cmp1 c e with
      | eq =>
        have hdf : cmp2 d f = .lt := by
          simpa [pairCmp, hce] using hqr
        have hae : cmp1 a e = .eq := h1eqEq a c e ⟨hac, hce⟩
        have hbf : cmp2 b f = .lt := h2ltLt b d f ⟨hbd, hdf⟩
        simp [pairCmp, hae, hbf]
      | lt =>
        have hae : cmp1 a e = .lt := h1eqLt a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | gt => simp [pairCmp, hce] at hqr
    | lt =>
      cases hce : cmp1 c e with
      | eq =>
        have hdf : cmp2 d f = .lt := by
          simpa [pairCmp, hce] using hqr
        have hae : cmp1 a e = .lt := h1ltEq a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | lt =>
        have hae : cmp1 a e = .lt := h1ltLt a c e ⟨hac, hce⟩
        simp [pairCmp, hae]
      | gt => simp [pairCmp, hce] at hqr

end Flapjack.FiniteMap.Comparison
