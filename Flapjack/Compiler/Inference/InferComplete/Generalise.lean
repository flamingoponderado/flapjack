module

public import Flapjack.Compiler.Inference.Infer.Generalise
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.FiniteMap.BroadCodec

@[expose] public section

/-! Generalization of already-closed inference types. -/

namespace Flapjack.Compiler.Inference.InferComplete
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Generalise

/-- The canonical input map witness for `generalise_no_uvars`. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseNoUvars_s
    (s : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem checkTListForallLocal {n : Nat} {uvars : Nat → Prop}
    {ts : List InferT} :
    checkTList n uvars ts ↔ ∀ t ∈ ts, checkT n uvars t := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [checkTList_cons, List.mem_cons, forall_eq_or_imp, ih]

mutual
private theorem generaliseNoUvarsType (dbvars m n : Nat)
    (s : HolFiniteMapExact Nat Nat) (t : InferT)
    (h : checkT dbvars (fun _ => False) t) :
    generaliseMap m n s t = (0, s, t) := by
  cases t with
  | uvar v =>
    simp at h
  | varDb v =>
    simp [generaliseMap]
  | app ts name =>
    rw [checkT_app] at h
    have hts : ∀ x ∈ ts, checkT dbvars (fun _ => False) x :=
      checkTListForallLocal.mp h
    have hlist := generaliseNoUvarsList dbvars m n s ts hts
    simp [generaliseMap, hlist]
termination_by sizeOf t

private theorem generaliseNoUvarsList (dbvars m n : Nat)
    (s : HolFiniteMapExact Nat Nat) (ts : List InferT)
    (h : ∀ x ∈ ts, checkT dbvars (fun _ => False) x) :
    generaliseListMap m n s ts = (0, s, ts) := by
  cases ts with
  | nil => simp [generaliseListMap]
  | cons t ts =>
    have ht : checkT dbvars (fun _ => False) t := h t (by simp)
    have hts : ∀ x ∈ ts, checkT dbvars (fun _ => False) x := by
      intro x hx
      exact h x (by simp [hx])
    have hfirst := generaliseNoUvarsType dbvars m n s t ht
    have hrest := generaliseNoUvarsList dbvars m n s ts hts
    simp [generaliseListMap, hfirst, hrest]
termination_by sizeOf ts
end

/-- Original `generalise_no_uvars` (a `[local]` theorem of
`inferCompleteScript.sml`): generalizing a type checked with no unification
variables leaves the count, substitution and type unchanged. The statement
renders HOL's `check_t dbvars {}` as `checkT dbvars (fun _ => False)`, EVERY as
a bounded universal, and the finite-map substitution with the canonical
`HolFiniteMapExact` carrier named in the `fmap_as_finite_support_parameters`
qualifier.
Length note: HOL is 23 lines from the Theorem line through QED (15-37). The
Lean theorem is 13 lines and this module totals 94 lines including helpers and
the witness (about 4.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/proofs/inferCompleteScript.sml" "generalise_no_uvars"
  (fmap_as_finite_support_parameters := [s])]
theorem generaliseNoUvars :
    (∀ (t : InferT) (m n : Nat) (s : HolFiniteMapExact Nat Nat) (dbvars : Nat),
      checkT dbvars (fun _ => False) t →
      generaliseMap m n s t = (0, s, t)) ∧
    (∀ (ts : List InferT) (m n : Nat) (s : HolFiniteMapExact Nat Nat)
      (dbvars : Nat),
      (∀ x ∈ ts, checkT dbvars (fun _ => False) x) →
      generaliseListMap m n s ts = (0, s, ts)) := by
  constructor
  · intro t m n s dbvars h
    exact generaliseNoUvarsType dbvars m n s t h
  · intro ts m n s dbvars h
    exact generaliseNoUvarsList dbvars m n s ts h

end Flapjack.Compiler.Inference.InferComplete
