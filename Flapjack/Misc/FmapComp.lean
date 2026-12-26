module

public import Flapjack.Misc.FiniteMapApply
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.FiniteMap.ComposeExact
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.Misc.FiniteMapRange

@[expose] public section

/-!
# HOL `o_f` (`HOL/src/finite_maps/finite_mapScript.sml:1365-1400`)

HOL introduces `o_f` by `new_specification("o_f_DEF", ["o_f"], o_f_lemma)`:
`f o_f g` has the same domain as `g` and sends `x` to `f (FAPPLY g x)`.  The
tagged canonical `HolFiniteMapExact` translation is `composeFun` in
`Flapjack/FiniteMap/ComposeExact.lean` (`o_f_DEF`, with the
`fmap_as_finite_support_result` carrier witness); the theorems below state the
HOL observation laws over that tagged definition.
-/

namespace Flapjack

open Flapjack.HolFiniteMapExact

/-- Original `FLOOKUP_o_f`: the composed map looks up through `f`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FLOOKUP_o_f"]
theorem holFmapComp_lookup {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) (k : α) :
    (composeFun f g).lookup k = (g.lookup k).map f := rfl

/-- Original `o_f_FDOM`: composing with a function keeps the domain. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "o_f_FDOM"]
theorem holFmapComp_fdom {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) :
    g.domain = (composeFun f g).domain := by
  ext k
  change g.lookup k ≠ none ↔ (composeFun f g).lookup k ≠ none
  rw [holFmapComp_lookup]
  cases hsource : g.lookup k with
  | none => simp
  | some value => simp

/-- Original `FDOM_o_f`: the composed map's domain is the source domain. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FDOM_o_f"]
theorem holFmapComp_fdom' {α β γ : Type} (f : β → γ) (g : HolFiniteMapExact α β) :
    (composeFun f g).domain = g.domain :=
  (holFmapComp_fdom f g).symm

/-- Original `o_f_FAPPLY`: on the source domain the composed map applies `f` to
    the source value.  Both `Nonempty` instances render HOL's total `FAPPLY` on
    its unspecified out-of-domain value. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "o_f_FAPPLY"
  (total_function_inhabitants := [β, γ])]
theorem holFmapComp_fapply {α β γ : Type} [Nonempty β] [Nonempty γ] (f : β → γ)
    (g : HolFiniteMapExact α β) (x : α) (present : x ∈ g.domain) :
    holFapply (composeFun f g) x = f (holFapply g x) := by
  obtain ⟨value, hv⟩ : ∃ value, g.lookup x = some value := by
    cases hsource : g.lookup x with
    | none =>
      have hmem : g.lookup x ≠ none := present
      rw [hsource] at hmem
      exact absurd rfl hmem
    | some value => exact ⟨value, rfl⟩
  have hcomp : (composeFun f g).lookup x = some (f value) := by
    rw [holFmapComp_lookup, hv]
    rfl
  rw [holFapply_of_lookup hcomp, holFapply_of_lookup hv]

/-- Original `I_o_f` (`cakeml/compiler/inference/unifyScript.sml`, `[local]`):
    composing a map with the identity leaves it unchanged. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "I_o_f"]
theorem holFmapComp_id {α β : Type} (m : HolFiniteMapExact α β) :
    composeFun id m = m := by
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
    y ∈ holFrange (composeFun f g) := by
  obtain ⟨x, hy, hx⟩ := h
  rw [inFrangeFlookup] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by
    rw [holFmapComp_lookup, hk]
    simp [hy]⟩

end Flapjack
