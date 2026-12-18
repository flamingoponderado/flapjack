module

public import Flapjack.Misc.FiniteMapApply
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.Misc.FiniteMapRange

@[expose] public section

/-!
# HOL `o_f` (`HOL/src/finite_maps/finite_mapScript.sml:1365-1400`)

HOL introduces `o_f` by `new_specification("o_f_DEF", ["o_f"], o_f_lemma)`:
`f o_f g` has the same domain as `g` and sends `x` to `f (FAPPLY g x)`.  The
canonical `HolFiniteMapExact` translation keeps `g`'s support keys and maps each
present value through `f`; the two HOL observation theorems follow from that
lookup equation.  The definition itself stays untagged because HOL's
`o_f_DEF` is a specification, not a body (the `MAP_KEYS` precedent).
-/

namespace Flapjack

/-- Original `o_f_DEF`: post-compose a finite map with a function, keeping the
    map's domain and support keys.  Untagged: HOL introduces `o_f` by
    `new_specification`, so its declaration is the specification conjunction
    `FDOM (f o_f g) = FDOM g ∧ ∀x. x ∈ FDOM (f o_f g) ⇒ (f o_f g)⟨x⟩ = f g⟨x⟩`,
    not a function body; that specification is carried by the tagged theorems
    `holFmapComp_fdom` and `holFmapComp_fapply` below, as `MAP_KEYS` is handled.
    The definition keeps `g`'s support keys. -/
noncomputable def holFmapComp {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) :
    HolFiniteMapExact α γ where
  lookup key := (g.lookup key).map f
  finiteSupport := by
    obtain ⟨keys, hkeys⟩ := g.finiteSupport
    refine ⟨keys, ?_⟩
    intro key hlookup
    exact hkeys key (by
      cases hsource : g.lookup key with
      | none => simp [hsource] at hlookup
      | some value => simp)

/-- Original `FLOOKUP_o_f`: the composed map looks up through `f`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FLOOKUP_o_f"]
theorem holFmapComp_lookup {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) (k : α) :
    (holFmapComp f g).lookup k = (g.lookup k).map f := rfl

/-- Original `o_f_FDOM`: composing with a function keeps the domain. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "o_f_FDOM"]
theorem holFmapComp_fdom {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) :
    g.domain = (holFmapComp f g).domain := by
  ext k
  change g.lookup k ≠ none ↔ (holFmapComp f g).lookup k ≠ none
  rw [holFmapComp_lookup]
  cases hsource : g.lookup k with
  | none => simp
  | some value => simp

/-- Original `FDOM_o_f`: the composed map's domain is the source domain. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FDOM_o_f"]
theorem holFmapComp_fdom' {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) :
    (holFmapComp f g).domain = g.domain :=
  (holFmapComp_fdom f g).symm

/-- Original `o_f_FAPPLY`: on the source domain the composed map applies `f` to
    the source value.  Both `Nonempty` instances render HOL's total `FAPPLY` on
    its unspecified out-of-domain value. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "o_f_FAPPLY"
  (total_function_inhabitants := [β, γ])]
theorem holFmapComp_fapply {α β γ : Type} [Nonempty β] [Nonempty γ] (f : β → γ)
    (g : HolFiniteMapExact α β) (x : α) (present : x ∈ g.domain) :
    holFapply (holFmapComp f g) x = f (holFapply g x) := by
  obtain ⟨value, hv⟩ : ∃ value, g.lookup x = some value := by
    cases hsource : g.lookup x with
    | none =>
      have hmem : g.lookup x ≠ none := present
      rw [hsource] at hmem
      exact absurd rfl hmem
    | some value => exact ⟨value, rfl⟩
  have hcomp : (holFmapComp f g).lookup x = some (f value) := by
    rw [holFmapComp_lookup, hv]
    rfl
  rw [holFapply_of_lookup hcomp, holFapply_of_lookup hv]

/-- Original `I_o_f` (`cakeml/compiler/inference/unifyScript.sml`, `[local]`):
    composing a map with the identity leaves it unchanged. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "I_o_f"]
theorem holFmapComp_id {α β : Type} (m : HolFiniteMapExact α β) :
    holFmapComp id m = m := by
  apply HolFiniteMapExact.ext_lookup
  intro k
  rw [holFmapComp_lookup]
  cases hsource : m.lookup k with
  | none => rfl
  | some value => rfl

/-- Original `o_f_FRANGE2` (`typeSysPropsScript.sml`, source-local): a value of
    the composed map's range is a source range value sent through `f`.  The
    `Nonempty` instances render HOL's total `FAPPLY` inside `FRANGE`. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "o_f_FRANGE2"
  (total_function_inhabitants := [β, γ])]
theorem o_f_FRANGE2 {α β γ : Type} [Nonempty β] [Nonempty γ] (y : γ) (f : β → γ)
    (g : HolFiniteMapExact α β) (h : ∃ x, y = f x ∧ x ∈ holFrange g) :
    y ∈ holFrange (holFmapComp f g) := by
  obtain ⟨x, hy, hx⟩ := h
  rw [inFrangeFlookup] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by
    rw [holFmapComp_lookup, hk]
    simp [hy]⟩

end Flapjack
