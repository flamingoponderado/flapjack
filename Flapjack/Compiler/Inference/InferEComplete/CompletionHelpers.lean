module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferProps.EnvMonotone
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSysProps.Freevars

@[expose] public section

/-! Completion, environment-lookup and monotonicity helpers after
`infer_p_complete` in `infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Unify
  Flapjack.TypeSysProps

private theorem holFmapAsFiniteSupportParamWitness_subCompletionCompletes_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `sub_completion_completes`: a type checked against the first `n`
fresh variables completes under a well-formed substitution whose domain is
exactly those variables, provided every variable in the domain normalizes to a
type checked by `tvs`.  The substitution and walkstar models are equal to HOL's
definitions for well-formed substitutions only.  Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice.  Length note: HOL is
14 lines from the Theorem line through QED (1468-1481). Lean is 22 lines
(about 1.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "sub_completion_completes"
  (fmap_as_finite_support_parameters := [s])]
theorem subCompletionCompletes (s : HolFiniteMapExact Nat InferT)
    (n : Nat) (t : InferT) (tvs : Nat)
    (h : tWfs s ∧ checkT 0 (fun k => k < n) t ∧
      s.domain = {k : Nat | k < n} ∧
      (∀ uv : Nat, uv < n →
        checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)))) :
    checkT tvs (fun _ => False) (tWalkstar s t) := by
  rcases h with ⟨hw, hcheck, hdom, hground⟩
  have hg : ∀ uv : Nat, uv ∈ s.domain →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    apply hground uv
    rw [hdom] at huv
    simpa using huv
  have hless := (checkTLess s tvs (fun k => k < n)).1 t ⟨hw, hg, hcheck⟩
  have hpred : (fun v : Nat => v < n ∧ v ∉ s.domain) = (fun _ => False) := by
    funext v
    have hv : v ∈ s.domain ↔ v < n := by
      rw [hdom]
      simp
    simp [hv]
  rwa [hpred] at hless

/-- Original `lookup_var_bind_var_list`: looking up a variable in a bound
variable list consults the list first with mode 0 and otherwise falls through
to the type environment.  Length note: HOL is 15 lines from the Theorem line
through QED (1483-1497). Lean is 17 lines (about 1.1x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "lookup_var_bind_var_list"]
theorem lookupVarBindVarList
    (bindings : List (MlString × SemanticT)) (x : Ident MlString MlString)
    (tenvE : TenvValExp) (tenv : TypeEnv) :
    lookupVar x (bindVarList 0 bindings tenvE) tenv =
      match x with
      | .short id =>
        (match holALookup bindings id with
         | some t => some (0, t)
         | none => lookupVar x tenvE tenv)
      | .long _ _ => lookupVar x tenvE tenv := by
  cases x with
  | short id =>
    simp only [lookupVar, lookupVarE, tveLookup_bvl, deBruijnInc_zero.1]
    cases Flapjack.holALookup bindings id with
    | none => rfl
    | some t => rfl
  | long mn name => simp [lookupVar, lookupVarE]

/-- Original `ienv_val_ok_more`: enlarging the permitted unification-variable
set preserves the environment check.  HOL's first subset is rendered as the
pointwise implication `∀ n, cuvs n → cuvs' n`, and `count n` as `fun k => k < n`.
Length note: HOL is 10 lines from the Theorem line through QED (1756-1765).
Lean is 17 lines (about 1.7x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "ienv_val_ok_more"]
theorem ienvValOkMore {M N : Type} (cuvs : Nat → Prop)
    (env : Namespace M N (Nat × InferT)) (cuvs' : Nat → Prop)
    (uvs uvs' : Nat) :
    (ienvValOk cuvs env ∧ (∀ n, cuvs n → cuvs' n) → ienvValOk cuvs' env) ∧
    (ienvValOk (fun k => k < uvs) env ∧ uvs ≤ uvs' →
      ienvValOk (fun k => k < uvs') env) := by
  constructor
  · intro h
    rcases h with ⟨hok, hsub⟩
    unfold ienvValOk nsAll at hok ⊢
    intro id entry found
    exact checkTMore5.1 entry.2 cuvs entry.1 (hok id entry found) cuvs' hsub
  · intro h
    rcases h with ⟨hok, hle⟩
    unfold ienvValOk nsAll at hok ⊢
    intro id entry found
    exact checkTMore4.1 entry.2 uvs entry.1 (hok id entry found) uvs' hle

end Flapjack.Compiler.Inference.InferEComplete
