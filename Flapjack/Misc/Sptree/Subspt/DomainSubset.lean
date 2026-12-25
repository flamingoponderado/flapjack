module

public import Flapjack.Misc.Sptree.Subspt
public import Flapjack.Misc.Sptree.Wf
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace Flapjack

/-- A sparse subtree has no domain key absent from the containing tree. -/
@[hol "cakeml/misc/miscScript.sml" "subspt_domain_SUBSET"]
theorem sptSubspt_domainSubset {α : Type} (first second : Spt α)
    (relation : sptSubspt first second) :
    Set.Subset {k | sptDomain first k} {k | sptDomain second k} := by
  intro key member
  exact (relation key member).1

/-- Exact HOL `subspt_domain` (`sptreeScript.sml:1730-1735`): for unit
    payloads the sub-map relation is exactly domain containment, since equal
    keys force equal `()` lookups. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_domain"]
theorem sptSubsptDomainEq (t1 t2 : NumSet) :
    sptSubspt t1 t2 ↔ Set.Subset {k | sptDomain t1 k} {k | sptDomain t2 k} := by
  constructor
  · intro relation
    exact sptSubspt_domainSubset t1 t2 relation
  · intro subset key member
    have target : sptMem key t2 := subset member
    refine ⟨target, ?_⟩
    obtain ⟨first, hfirst⟩ := (sptMem_iff_lookup key t1).mp member
    obtain ⟨second, hsecond⟩ := (sptMem_iff_lookup key t2).mp target
    rw [hfirst, hsecond]

/-- Exact HOL `num_set_domain_eq` (`sptreeScript.sml:1878-1887`): two
    well-formed unit-payload trees are equal exactly when their domains agree.
    HOL uses `spt_eq_thm`; the port does the same and closes each key with the
    unit payload being a subsingleton. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "num_set_domain_eq"]
theorem sptNumSetDomainEq (t1 t2 : NumSet)
    (valid : sptWf t1 = true ∧ sptWf t2 = true) :
    (sptDomain t1 = sptDomain t2) ↔ t1 = t2 := by
  rw [sptEqThm t1 t2 valid]
  constructor
  · intro domains key
    have pointwise := congrFun domains key
    cases h1 : sptLookup key t1 with
    | none =>
        cases h2 : sptLookup key t2 with
        | none => rfl
        | some v =>
            have contradictory := iff_of_eq pointwise
            simp [sptDomain, h1, h2] at contradictory
    | some u =>
        cases h2 : sptLookup key t2 with
        | none =>
            have contradictory := iff_of_eq pointwise
            simp [sptDomain, h1, h2] at contradictory
        | some v => simp
  · intro equal
    funext key
    simp [sptDomain, equal key]

end Flapjack
