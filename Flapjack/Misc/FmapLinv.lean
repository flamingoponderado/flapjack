module

public import Flapjack.Misc.FiniteMapApply
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.Misc.PredSet

@[expose] public section

/-!
# HOL `fmap_linv` (`cakeml/misc/miscScript.sml:1527`)

HOL's `fmap_linv f1 f2` says `f2` is the inverse map of `f1`: its domain is
the range of `f1`, and it sends each `FAPPLY f1 x` back to `x`.  Both `|->`
arguments use the canonical `HolFiniteMapExact` translation, recorded by the
`fmap_as_finite_support_relation` qualifier; the `Nonempty` instances render
HOL's total `FAPPLY` on its unspecified out-of-domain value, recorded by
`total_function_inhabitants`.
-/

namespace Flapjack

/-- HOL `fmap_linv_def` (`miscScript.sml:1527`): `f2` is the inverse of `f1`.
    `FAPPLY` is only ever applied inside `FDOM f1`, so `α` needs no
    inhabitancy instance. -/
@[hol "cakeml/misc/miscScript.sml" "fmap_linv_def"
  (fmap_as_finite_support_relation := [f1, f2])
  (total_function_inhabitants := [β])]
noncomputable def fmapLinv {α β : Type} [Nonempty β] (f1 : HolFiniteMapExact α β)
    (f2 : HolFiniteMapExact β α) : Prop :=
  f2.domain = holFrange f1 ∧
    ∀ x, x ∈ f1.domain → f2.lookup (holFapply f1 x) = some x

/-- HOL `fmap_linv_FAPPLY` (`miscScript.sml:1562`): an inverse map recovers the
    key of a defined entry.  Both maps are canonical finite-support carriers;
    the two instances are HOL's total `FAPPLY` renderings. -/
@[hol "cakeml/misc/miscScript.sml" "fmap_linv_FAPPLY"
  (fmap_as_finite_support_relation := [f, g])
  (total_function_inhabitants := [α, β])]
theorem fmapLinv_FAPPLY {α β : Type} [Nonempty α] [Nonempty β]
    (f : HolFiniteMapExact α β) (g : HolFiniteMapExact β α)
    (x : α) (h : fmapLinv f g ∧ x ∈ f.domain) :
    holFapply g (holFapply f x) = x := by
  obtain ⟨hlinv, hx⟩ := h
  exact holFapply_of_lookup (hlinv.2 x hx)

/-- Canonical codec for `fmapLinv_unique`'s source map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fmapLinv_unique_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical codec for the first inverse map of `fmapLinv_unique`. -/
theorem holFmapAsFiniteSupportParamWitness_fmapLinv_unique_f1 {α β : Type}
    (f1 : HolFiniteMapExact β α) (key : β) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f1)).lookup key = f1.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f1)).finiteSupport = f1.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f1) = f1 := by
  cases f1
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical codec for the second inverse map of `fmapLinv_unique`. -/
theorem holFmapAsFiniteSupportParamWitness_fmapLinv_unique_f2 {α β : Type}
    (f2 : HolFiniteMapExact β α) (key : β) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f2)).lookup key = f2.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f2)).finiteSupport = f2.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f2) = f2 := by
  cases f2
  exact ⟨rfl, rfl, rfl⟩

/-- HOL `fmap_linv_unique` (`miscScript.sml:1532`): a map has at most one
    inverse, so two inverses of `f` are equal.  All three maps are canonical
    finite-support carriers, recorded by the parameter qualifier.  The single
    `Nonempty β` instance renders HOL's total `FAPPLY` through the tagged
    producer `fmapLinv` (whose body applies `holFapply`); the manifest records
    it as `inherited_from: fmapLinv`, the reviewed transitive rendering. -/
@[hol "cakeml/misc/miscScript.sml" "fmap_linv_unique"
  (fmap_as_finite_support_parameters := [f, f1, f2])
  (total_function_inhabitants := [β])]
theorem fmapLinv_unique {α β : Type} [Nonempty β]
    (f : HolFiniteMapExact α β) (f1 : HolFiniteMapExact β α)
    (f2 : HolFiniteMapExact β α)
    (h : fmapLinv f f1 ∧ fmapLinv f f2) : f1 = f2 := by
  obtain ⟨h1, h2⟩ := h
  have hfun : f1.lookup = f2.lookup := by
    funext k
    by_cases hk : ∃ x, x ∈ f.domain ∧ holFapply f x = k
    · obtain ⟨x, hx, rfl⟩ := hk
      rw [h1.2 x hx, h2.2 x hx]
    · have hk1 : f1.lookup k = none := by
        by_contra hne
        have hmem : k ∈ f1.domain := hne
        rw [h1.1] at hmem
        simp only [holFrange] at hmem
        exact hk hmem
      have hk2 : f2.lookup k = none := by
        by_contra hne
        have hmem : k ∈ f2.domain := hne
        rw [h2.1] at hmem
        simp only [holFrange] at hmem
        exact hk hmem
      rw [hk1, hk2]
  cases f1 with
  | mk l1 s1 =>
    cases f2 with
    | mk l2 s2 =>
      simp only at hfun
      simp only [hfun]

/-- Canonical codec for `injHasFmapLinv`'s source map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_injHasFmapLinv_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical codec for `injHasFmapLinv`'s existential inverse map. -/
theorem holFmapAsFiniteSupportExistentialWitness_injHasFmapLinv_g {α β : Type}
    (g : HolFiniteMapExact β α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad g)).lookup = g.lookup ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad g)).finiteSupport = g.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad g) = g := by
  cases g
  exact ⟨rfl, rfl, rfl⟩

/-- Original `INJ_has_fmap_linv`: an injection on its own domain has an inverse
map. The support of the inverse is the source map's support keys taken through
`FAPPLY`; HOL gets that from `FUN_FMAP`, whose support is the source range.
The map parameter `f` and the existential inverse `g` both use the canonical
`HolFiniteMapExact` carrier, recorded by the parameter and existential
qualifiers; the `Nonempty β` instance renders HOL's total `FAPPLY` on its
unspecified out-of-domain value.
Length note: about 4.5x the 8-line HOL proof. The extra lines are the explicit
`HolFiniteMapExact` construction (the choice-based lookup plus its finite-support
witness), which HOL obtains from the primitive `FUN_FMAP`; no extra mathematics
is added. -/
@[hol "cakeml/misc/miscScript.sml" "INJ_has_fmap_linv"
  (fmap_as_finite_support_parameters := [f])
  (fmap_as_finite_support_existentials := [g])
  (total_function_inhabitants := [β])]
theorem injHasFmapLinv {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β)
    (inj : holInj (holFapply f) f.domain (holFrange f)) :
    ∃ g : HolFiniteMapExact β α, fmapLinv f g := by
  classical
  obtain ⟨-, hinj⟩ := inj
  obtain ⟨keys, hkeys⟩ := f.finiteSupport
  let g : HolFiniteMapExact β α :=
    { lookup := fun y =>
        if h : ∃ x, x ∈ f.domain ∧ holFapply f x = y then some (Classical.choose h) else none
      finiteSupport := ⟨keys.map (holFapply f), by
        intro y hy
        have hex : ∃ x, x ∈ f.domain ∧ holFapply f x = y := by
          by_contra hno
          simp [hno] at hy
        obtain ⟨x, hx, hxy⟩ := hex
        have hxk : x ∈ keys := hkeys x hx
        exact List.mem_map.2 ⟨x, hxk, hxy⟩⟩ }
  refine ⟨g, ?_, ?_⟩
  · funext y
    apply propext
    constructor
    · intro hdom
      change g.lookup y ≠ none at hdom
      by_contra hno
      have hnone : g.lookup y = none := by
        simp only [g]
        exact dite_eq_right hno
      rw [hnone] at hdom
      exact hdom rfl
    · intro hrange
      change g.lookup y ≠ none
      obtain ⟨x, hx, hxy⟩ := hrange
      have hex : ∃ x', x' ∈ f.domain ∧ holFapply f x' = y := ⟨x, hx, hxy⟩
      have hsome : g.lookup y = some (Classical.choose hex) := by
        simp only [g]
        exact dite_eq_left hex
      rw [hsome]
      exact Option.some_ne_none _
  · intro x hx
    have hex : ∃ x', x' ∈ f.domain ∧ holFapply f x' = holFapply f x := ⟨x, hx, rfl⟩
    have hchoice := Classical.choose_spec hex
    have hsame : Classical.choose hex = x := hinj _ _ ⟨hchoice.1, hx⟩ hchoice.2
    have hsome : g.lookup (holFapply f x) = some (Classical.choose hex) := by
      simp only [g]
      exact dite_eq_left hex
    rw [hsome, hsame]

/-- Canonical codec for `hasFmapLinvInj`'s source map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_hasFmapLinvInj_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical codec for `hasFmapLinvInj`'s existential inverse map. -/
theorem holFmapAsFiniteSupportExistentialWitness_hasFmapLinvInj_g {α β : Type}
    (g : HolFiniteMapExact β α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad g)).lookup = g.lookup ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad g)).finiteSupport = g.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad g) = g := by
  cases g
  exact ⟨rfl, rfl, rfl⟩

/-- Original `has_fmap_linv_inj`: having an inverse map is exactly injectivity
on the domain. The map parameter `f` and the existential inverse `g` both use
the canonical `HolFiniteMapExact` carrier, recorded by the parameter and
existential qualifiers; the `Nonempty β` instance renders HOL's total `FAPPLY`
on its unspecified out-of-domain value. -/
@[hol "cakeml/misc/miscScript.sml" "has_fmap_linv_inj"
  (fmap_as_finite_support_parameters := [f])
  (fmap_as_finite_support_existentials := [g])
  (total_function_inhabitants := [β])]
theorem hasFmapLinvInj {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β) :
    (∃ g : HolFiniteMapExact β α, fmapLinv f g) ↔
      holInj (holFapply f) f.domain (holFrange f) := by
  constructor
  · rintro ⟨g, hdomain, hlookup⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact ⟨x, hx, rfl⟩
    · intro x y hxy heq
      have hx' : g.lookup (holFapply f x) = some x := hlookup x hxy.1
      have hy' : g.lookup (holFapply f y) = some y := hlookup y hxy.2
      rw [heq] at hx'
      rw [hx'] at hy'
      exact Option.some.inj hy'
  · intro inj
    exact injHasFmapLinv f inj

end Flapjack
