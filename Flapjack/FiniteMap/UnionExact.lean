module

public import Flapjack.Pancake.Semantics.CrepSem.HOLState
public import Flapjack.FiniteMap.BroadCodec
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.FiniteMap.SubmapExact
public import Flapjack.Misc.FiniteMapApply

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Flapjack.HolFiniteMapExact

/-- The constant introduced by HOL's `FUNION_DEF` specification, using the
canonical finite-support carrier. The accompanying `union_spec` proves the
whole specification, which determines the map by domain and lookup extensionality. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FUNION_DEF" (fmap_as_finite_support_result)]
def union (left right : HolFiniteMapExact α β) : HolFiniteMapExact α β where
  lookup key := match left.lookup key with
    | none => right.lookup key
    | some value => some value
  finiteSupport := by
    obtain ⟨leftKeys, hleft⟩ := left.finiteSupport
    obtain ⟨rightKeys, hright⟩ := right.finiteSupport
    refine ⟨leftKeys ++ rightKeys, ?_⟩
    intro key h
    cases hl : left.lookup key with
    | none =>
      exact List.mem_append.mpr (Or.inr (hright key (by simpa [hl] using h)))
    | some value =>
      exact List.mem_append.mpr (Or.inl (hleft key (by simp [hl])))

/-- Independent lookup-level union for the finite-support codec witness. -/
def unionRaw (left right : α → Option β) (key : α) : Option β :=
  match left key with
  | none => right key
  | some value => some value

/-- The canonical union agrees with raw left-biased lookup. -/
theorem holFmapAsFiniteSupportResultWitness_union
    (left right : HolFiniteMapExact α β) (key : α) :
    (union left right).lookup key = unionRaw left.lookup right.lookup key := rfl

/-- Canonical map codec roundtrip for the `FLOOKUP_FUNION` first map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_lookup_union_left {α β : Type}
    (left : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad left)).lookup key = left.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad left)).finiteSupport = left.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad left) = left := by
  cases left
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical map codec roundtrip for the `FLOOKUP_FUNION` second map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_lookup_union_right {α β : Type}
    (right : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad right)).lookup key = right.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad right)).finiteSupport = right.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad right) = right := by
  cases right
  exact ⟨rfl, rfl, rfl⟩

/-- Original `FLOOKUP_FUNION`: looking up the left-biased union returns the left
map's value where it is defined and the right map's value elsewhere. -/
@[simp, hol "HOL/src/finite_maps/finite_mapScript.sml" "FLOOKUP_FUNION"
  (fmap_as_finite_support_parameters := [left, right])]
theorem lookup_union {α β : Type} (left : HolFiniteMapExact α β) (right : HolFiniteMapExact α β)
    (key : α) :
    (left.union right).lookup key =
      match left.lookup key with
      | none => right.lookup key
      | some value => some value := rfl

/-- The union domain is exactly the union of the two defined lookup domains;
this infrastructure theorem assumes neither domain containment nor disjointness. -/
theorem union_defined_iff (left right : HolFiniteMapExact α β) (key : α) :
    (left.union right).lookup key ≠ none ↔
      left.lookup key ≠ none ∨ right.lookup key ≠ none := by
  cases hl : left.lookup key <;> simp [lookup_union, hl]

open Classical in
/-- The theorem returned by HOL's `FUNION_DEF` specification. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FUNION_DEF"
  (fmap_as_finite_support_parameters := [left, right])
  (total_function_inhabitants := [β])]
theorem union_spec {α β : Type} [Nonempty β]
    (left : HolFiniteMapExact α β) (right : HolFiniteMapExact α β) :
    (left.union right).domain = left.domain ∪ right.domain ∧
      ∀ x, holFapply (left.union right) x =
        if x ∈ left.domain then holFapply left x else holFapply right x := by
  constructor
  · ext x
    exact union_defined_iff left right x
  · intro x
    have domainEq : (x ∈ left.domain) ↔ left.lookup x ≠ none := Iff.rfl
    simp only [domainEq]
    cases h : left.lookup x <;> simp [holFapply, lookup_union, h]

/-- HOL's `FUNION_COMM`: union is commutative when the domains are disjoint.
HOL states the premise as `DISJOINT (FDOM f) (FDOM g)`, which is the same
condition as "no key is defined in both maps"; the Lean statement writes it as
the pointwise lookup exclusion. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FUNION_COMM"]
theorem union_comm {α β : Type} (f g : HolFiniteMapExact α β)
    (disjoint : ∀ key, f.lookup key ≠ none → g.lookup key ≠ none → False) :
    f.union g = g.union f := by
  have hfun : ∀ key, (f.union g).lookup key = (g.union f).lookup key := by
    intro key
    simp only [lookup_union]
    cases hf : f.lookup key with
    | none =>
      cases hg : g.lookup key with
      | none => simp
      | some value => simp
    | some value =>
      have hg : g.lookup key = none := by
        cases hg' : g.lookup key with
        | none => rfl
        | some other => exact (disjoint key (by simp [hf]) (by simp [hg'])).elim
      simp [hg]
  cases f with
  | mk fl fs =>
    cases g with
    | mk gl gs =>
      simp only [union] at hfun ⊢
      congr 1
      exact funext hfun

private def toBroad (map : HolFiniteMapExact α β) := map.lookup

private def ofBroad (lookup : α → Option β)
    (finite : ∃ keys : List α, ∀ key, lookup key ≠ none → key ∈ keys) :
    HolFiniteMapExact α β := ⟨lookup, finite⟩

/-- The first map argument has the canonical lookup/support codec. -/
theorem holFmapAsFiniteSupportParamWitness_union_spec_left
    (left : HolFiniteMapExact α β) (key : α) :
    (ofBroad (toBroad left) left.finiteSupport).lookup key = left.lookup key ∧
    (ofBroad (toBroad left) left.finiteSupport).finiteSupport = left.finiteSupport ∧
    ofBroad (toBroad left) left.finiteSupport = left := by
  cases left
  exact ⟨rfl, rfl, rfl⟩

/-- The second map argument has the canonical lookup/support codec. -/
theorem holFmapAsFiniteSupportParamWitness_union_spec_right
    (right : HolFiniteMapExact α β) (key : α) :
    (ofBroad (toBroad right) right.finiteSupport).lookup key = right.lookup key ∧
    (ofBroad (toBroad right) right.finiteSupport).finiteSupport = right.finiteSupport ∧
    ofBroad (toBroad right) right.finiteSupport = right :=
  holFmapAsFiniteSupportParamWitness_union_spec_left right key

/-- HOL's `SUBMAP_FUNION`: a map is a submap of the left-biased union when
    it is a submap of the left operand, or a submap of the right operand with
    the two domains disjoint. -/
theorem submap_union {α β : Type} (f g h : HolFiniteMapExact α β)
    (premise : f.submap g ∨
      (∀ key, f.lookup key ≠ none → g.lookup key ≠ none → False) ∧ f.submap h) :
    f.submap (g.union h) := by
  rcases premise with hleft | ⟨hdisj, hright⟩
  · intro key value found
    rw [lookup_union, hleft key value found]
  · intro key value found
    have hgNone : g.lookup key = none := by
      cases hg : g.lookup key with
      | none => rfl
      | some v => exact (hdisj key (by simp [found]) (by simp [hg])).elim
    rw [lookup_union, hgNone]
    exact hright key value found

end Flapjack.HolFiniteMapExact
