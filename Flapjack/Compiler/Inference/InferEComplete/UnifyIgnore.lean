module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.Unify.Compat
public import Flapjack.Compiler.Inference.Unify.ListUnification
public import Flapjack.Compiler.Inference.Unify.Walkstar.Induction
public import Flapjack.Compiler.Inference.Unify.Walkstar.Variable

@[expose] public section

/-! Ignore laws and grounded-type lemmas after `t_walk_submap_walkstar` in
`infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Unify

private theorem finiteMapWitness (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem tsUnifyModelIgnore (s : HolFiniteMapExact Nat InferT)
    (ts : List InferT) :
    ∀ ts' : List InferT,
      (∀ a ∈ ts, ∀ t', tWalkstar s a = tWalkstar s t' →
        tUnifyModel s a t' = some s) →
      ts.map (tWalkstar s) = ts'.map (tWalkstar s) →
      tsUnifyModel s ts ts' = some s := by
  induction ts with
  | nil =>
    intro ts' _ hmap
    cases ts' with
    | nil => rfl
    | cons b bs => simp at hmap
  | cons a ts ih =>
    intro ts' hall hmap
    cases ts' with
    | nil => simp at hmap
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hhead := hall a (by simp) b hmap.1
      have htail := ih bs (fun c hc => hall c (by simp [hc])) hmap.2
      simp only [tsUnifyModel, hhead]
      simpa using htail

private theorem tUnifyIgnoreType (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ t t' : InferT, tWalkstar s t = tWalkstar s t' →
      tUnifyModel s t t' = some s := by
  apply tWalkstarInd s hw
  intro t ih t' heq
  rw [walkstarEqn s hw t, walkstarEqn s hw t'] at heq
  rw [tUnifyEqn t t' s hw]
  cases h1 : tWalk s t with
  | varDb n =>
    cases h2 : tWalk s t' with
    | varDb n' =>
      simp only [h1, h2] at heq ⊢
      have hn : n = n' := by simpa using heq
      subst hn
      simp
    | app ts tc =>
      simp only [h1, h2] at heq
      cases heq
    | uvar v =>
      simp only [h1, h2] at heq
      cases heq
  | app ts tc =>
    cases h2 : tWalk s t' with
    | varDb n =>
      simp only [h1, h2] at heq
      cases heq
    | app ts' tc' =>
      simp only [h1, h2] at heq ⊢
      simp only [InferT.app.injEq] at heq
      obtain ⟨hmap, htc⟩ := heq
      subst htc
      have hunify : tsUnifyModel s ts ts' = some s :=
        tsUnifyModelIgnore s ts ts'
          (fun a ha t'' heq' => ih ts tc a ⟨h1, ha⟩ t'' heq') hmap
      simp [hunify]
    | uvar v =>
      simp only [h1, h2] at heq
      cases heq
  | uvar v =>
    cases h2 : tWalk s t' with
    | varDb n =>
      simp only [h1, h2] at heq
      cases heq
    | app ts tc =>
      simp only [h1, h2] at heq
      cases heq
    | uvar v' =>
      simp only [h1, h2] at heq ⊢
      have hv : v = v' := by simpa using heq
      subst hv
      simp

/-- Original `t_unify_ignore`: unifying types or type lists that already have
equal normalization under a well-formed substitution returns the substitution
unchanged.  The unification and normalization models are equal to HOL's
definitions for well-formed substitutions only.  Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice.  Both conjuncts carry
t_wfs s.  Length note: HOL is 20 lines from the Theorem line through QED
(423-442). Lean is 13 lines plus 74 lines of private helpers, 87 including
helpers (about 4.4x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_unify_ignore"
  (fmap_as_finite_support_relation := [s])]
theorem tUnifyIgnore :
    (∀ (s : HolFiniteMapExact Nat InferT) (t t' : InferT),
      tWfs s → tWalkstar s t = tWalkstar s t' →
        tUnifyModel s t t' = some s) ∧
    ∀ (s : HolFiniteMapExact Nat InferT) (ts ts' : List InferT),
      tWfs s → ts.map (tWalkstar s) = ts'.map (tWalkstar s) →
        tsUnifyModel s ts ts' = some s := by
  constructor
  · intro s t t' hw heq
    exact tUnifyIgnoreType s hw t t' heq
  · intro s ts ts' hw hmap
    exact tsUnifyModelIgnore s ts ts'
      (fun a _ t' heq => tUnifyIgnoreType s hw a t' heq) hmap

/-- The canonical map parameter witness for `pure_add_constraints_ignore`. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsIgnore_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `pure_add_constraints_ignore`: a list of constraints already equal
after normalization leaves a well-formed substitution unchanged.  The
constraint relation is equal to HOL's definition for well-formed substitutions
only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice.  This theorem carries t_wfs s.  Length note: HOL is 11 lines from the
Theorem line through QED (444-454). Lean is 15 lines (about 1.4x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_ignore"
  (fmap_as_finite_support_parameters := [s])]
theorem pureAddConstraintsIgnore (s : HolFiniteMapExact Nat InferT)
    (ls : List (InferT × InferT))
    (h : tWfs s ∧ ∀ p ∈ ls, tWalkstar s p.1 = tWalkstar s p.2) :
    pureAddConstraints s ls s := by
  induction ls generalizing s with
  | nil => simp [pureAddConstraints]
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    rcases h with ⟨hw, hevery⟩
    simp only [List.mem_cons, forall_eq_or_imp] at hevery
    rcases hevery with ⟨hxy, hrest⟩
    simp only [pureAddConstraints]
    refine ⟨s, ?_, ?_⟩
    · exact tUnifyIgnore.1 s x y hw hxy
    · exact ih s ⟨hw, hrest⟩

/-- The canonical source-map parameter witness for `t_compat_ground`. -/
theorem holFmapAsFiniteSupportParamWitness_tCompatGround_a
    (a : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad a)).lookup key = a.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad a)).finiteSupport =
        a.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad a) = a :=
  finiteMapWitness a key

/-- The canonical target-map parameter witness for `t_compat_ground`. -/
theorem holFmapAsFiniteSupportParamWitness_tCompatGround_b
    (b : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).lookup key = b.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).finiteSupport =
        b.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b) = b :=
  finiteMapWitness b key

/-- Original `t_compat_ground`: compatible substitutions preserve grounded
unification variables and their checked normalization.  The compatibility and
normalization models are equal to HOL's definitions for well-formed
substitutions only.  Outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice.  The t_compat premise includes t_wfs a and t_wfs b.  Length
note: HOL is 14 lines from the Theorem line through QED (457-470). Lean is 26
lines (about 1.9x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_compat_ground"
  (fmap_as_finite_support_parameters := [a, b])]
theorem tCompatGround (a : HolFiniteMapExact Nat InferT)
    (b : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (h : tCompat a b) :
    ∀ uv : Nat, uv ∈ a.domain ∧
      checkT tvs (fun _ => False) (tWalkstar a (.uvar uv)) →
      uv ∈ b.domain ∧
        checkT tvs (fun _ => False) (tWalkstar b (.uvar uv)) := by
  intro uv hpre
  rcases hpre with ⟨hmemA, hchecked⟩
  rcases h with ⟨hwA, hwB, hcompat⟩
  have hT := tWalkstarNoVars tvs (tWalkstar a (.uvar uv)) b ⟨hwB, hchecked⟩
  have hwalkB : tWalkstar b (.uvar uv) = tWalkstar a (.uvar uv) := by
    rw [← hcompat (.uvar uv)]
    exact hT
  have hneA : tWalkstar a (.uvar uv) ≠ .uvar uv := by
    intro heq
    exact ((tWalkstarTuvarProps a uv hwA).mpr heq) hmemA
  have hneB : tWalkstar b (.uvar uv) ≠ .uvar uv := by
    intro heq
    exact hneA (by rw [← hwalkB, heq])
  have hmemB : uv ∈ b.domain := by
    by_contra hnot
    exact hneB ((tWalkstarTuvarProps b uv hwB).mp hnot)
  refine ⟨hmemB, ?_⟩
  rw [hwalkB]
  exact hchecked

/-- The canonical map parameter witness for `t_walkstar_tuvar_props2`. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarTuvarProps2_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `t_walkstar_tuvar_props2`: if normalization of a type is a
unification variable, the original type is also that variable with the same
index, and membership in the domain is determined by whether the index equals
the normalized variable.  The walkstar model is equal to HOL's definition for
well-formed substitutions only.  Outside t_wfs HOL leaves t_walkstar unspecified
and Lean makes a choice.  This theorem carries t_wfs s.  Length note: HOL is 19
lines from the Theorem line through QED (472-490). Lean is 27 lines (about
1.4x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_walkstar_tuvar_props2"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarTuvarProps2 (s : HolFiniteMapExact Nat InferT) (x : InferT)
    (uv : Nat) (h : tWfs s ∧ tWalkstar s x = .uvar uv) :
    ∃ k : Nat, x = .uvar k ∧
      (k = uv → k ∉ s.domain) ∧
      (k ≠ uv → k ∈ s.domain) := by
  rcases h with ⟨hw, heq⟩
  cases x with
  | varDb n =>
    rw [(tWalkstarEqn1 s n [] 0 hw).1] at heq
    cases heq
  | app ts tc =>
    rw [(tWalkstarEqn1 s 0 ts tc hw).2] at heq
    cases heq
  | uvar n =>
    refine ⟨n, rfl, ?_, ?_⟩
    · intro hn
      have heqN : tWalkstar s (.uvar n) = .uvar n := by
        simpa [hn] using heq
      exact (tWalkstarTuvarProps s n hw).mpr heqN
    · intro hne
      by_contra hnot
      have heqN : tWalkstar s (.uvar n) = .uvar n :=
        (tWalkstarTuvarProps s n hw).mp hnot
      have hvu : uv = n := by
        have := heq.symm.trans heqN
        simpa using this
      exact hne hvu.symm

mutual
private theorem checkTLessType (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (uvars : Nat → Prop) (t : InferT)
    (h : tWfs s ∧
      (∀ uv : Nat, uv ∈ s.domain →
        checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      checkT 0 uvars t) :
    checkT n (fun v => uvars v ∧ v ∉ s.domain) (tWalkstar s t) := by
  rcases h with ⟨hw, huvs, hcheck⟩
  cases t with
  | varDb k =>
    rw [checkT_varDb] at hcheck
    exact absurd hcheck (Nat.not_lt_zero k)
  | app ts tc =>
    have hlist : checkTList 0 uvars ts :=
      (checkT_app 0 tc uvars ts).mp hcheck
    rw [(tWalkstarEqn1 s 0 ts tc hw).2, checkT_app]
    exact (checkTListForall n (fun v => uvars v ∧ v ∉ s.domain)
      (ts.map (tWalkstar s))).mpr
        (checkTLessList s n uvars ts ⟨hw, huvs,
          fun a ha => (checkTListForall 0 uvars ts).mp hlist a ha⟩)
  | uvar k =>
    have hk : uvars k := (checkT_uvar 0 k uvars).mp hcheck
    by_cases hmem : k ∈ s.domain
    · exact checkTMore5.1 _ (fun _ => False) n (huvs k hmem)
        (fun v => uvars v ∧ v ∉ s.domain) (fun v hv => hv.elim)
    · have heq : tWalkstar s (.uvar k) = .uvar k :=
        (tWalkstarTuvarProps s k hw).mp hmem
      rw [heq]
      exact (checkT_uvar n k (fun v => uvars v ∧ v ∉ s.domain)).mpr ⟨hk, hmem⟩
termination_by sizeOf t

private theorem checkTLessList (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (uvars : Nat → Prop) (ts : List InferT)
    (h : tWfs s ∧
      (∀ uv : Nat, uv ∈ s.domain →
        checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      ∀ t ∈ ts, checkT 0 uvars t) :
    ∀ t ∈ ts.map (tWalkstar s),
      checkT n (fun v => uvars v ∧ v ∉ s.domain) t := by
  rcases h with ⟨hw, huvs, hcheck⟩
  cases ts with
  | nil =>
    intro t ht
    simp at ht
  | cons a rest =>
    intro t ht
    simp only [List.map_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact checkTLessType s n uvars a ⟨hw, huvs, hcheck a (by simp)⟩
    · exact checkTLessList s n uvars rest
        ⟨hw, huvs, fun x hx => hcheck x (by simp [hx])⟩ t ht
termination_by sizeOf ts
end

/-- The canonical map parameter witness for `check_t_less`. -/
theorem holFmapAsFiniteSupportParamWitness_checkTLess_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `check_t_less`: walking under a completed well-formed substitution
removes every variable in its domain from the checked uvar set.  The source
predicate `uvars` and the intersection with the complement of `FDOM s` are
rendered with the Prop-valued `checkT` carrier as `fun v => uvars v ∧
v ∉ s.domain`.  The walkstar model is equal to HOL's definition for well-formed
substitutions only.  Outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice.  Both conjuncts carry t_wfs s.  Length note: HOL is 27 lines
from the Theorem line through QED (493-519). Lean is 20 lines plus 51 lines of
private helpers, 71 including helpers (about 2.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "check_t_less"
  (fmap_as_finite_support_parameters := [s])]
theorem checkTLess (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (uvars : Nat → Prop) :
    (∀ t : InferT,
      tWfs s ∧
      (∀ uv : Nat, uv ∈ s.domain →
        checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      checkT 0 uvars t →
        checkT n (fun v => uvars v ∧ v ∉ s.domain) (tWalkstar s t)) ∧
    ∀ ts : List InferT,
      tWfs s ∧
      (∀ uv : Nat, uv ∈ s.domain →
        checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      (∀ t ∈ ts, checkT 0 uvars t) →
        ∀ t ∈ ts.map (tWalkstar s),
          checkT n (fun v => uvars v ∧ v ∉ s.domain) t := by
  constructor
  · intro t h
    exact checkTLessType s n uvars t h
  · intro ts h
    exact checkTLessList s n uvars ts h

end Flapjack.Compiler.Inference.InferEComplete
