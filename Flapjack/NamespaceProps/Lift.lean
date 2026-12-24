module

public import Flapjack.NamespaceProps.LiftDomains

@[expose] public section

/-! Namespace-lifting infrastructure shared by frontend simulation proofs. -/
namespace Flapjack.NamespaceHOL

/-- Flapjack infrastructure: lifting namespaces with equal value domains
preserves domain equality, as needed by the frontend HOL proofs. -/
theorem nsDom_lift_eq {M N V W : Type} [DecidableEq M] [DecidableEq N]
    (mn : M) (left : Namespace M N V) (right : Namespace M N W)
    (domain : nsDom left = nsDom right) : nsDom (nsLift mn left) = nsDom (nsLift mn right) := by
  apply Set.ofPred.inj
  rw [nsDom_nsLift, nsDom_nsLift, congrArg Set.ofPred domain]

/-- Flapjack infrastructure: lifting namespaces with equal module domains
preserves module-domain equality, as needed by the frontend HOL proofs. -/
theorem nsDomMod_lift_eq {M N V W : Type} [DecidableEq M]
    (mn : M) (left : Namespace M N V) (right : Namespace M N W)
    (domain : nsDomMod left = nsDomMod right) :
    nsDomMod (nsLift mn left) = nsDomMod (nsLift mn right) := by
  apply Set.ofPred.inj
  rw [nsDomMod_nsLift, nsDomMod_nsLift, congrArg Set.ofPred domain]

/-- Mapping and lifting commute for namespaces. -/
@[hol "cakeml/semantics/proofs/namespacePropsScript.sml" "nsLift_nsMap"]
theorem nsLift_nsMap {M N V W : Type} (f : V → W) (n : Namespace M N V) (mn : M) :
    nsLift mn (nsMap f n) = nsMap f (nsLift mn n) := by
  cases n with | bind vs ms =>
  simp [nsLift, nsMap]

end Flapjack.NamespaceHOL
