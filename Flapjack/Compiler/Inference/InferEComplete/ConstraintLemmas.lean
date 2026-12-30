module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.Unify.Compat

@[expose] public section

/-! Constraint and unification helper lemmas after `t_walk_submap_walkstar` in
`infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase
  Flapjack.Misc.Location

/-- Original `NOT_SOME_NONE`: an optional value distinct from every `SOME x` is
`NONE`.  Length note: HOL is 5 lines from the Theorem line through QED
(362-366). Lean is 5 lines (about 1.0x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "NOT_SOME_NONE"]
theorem notSomeNone {α : Type} (A : Option α) (h : ∀ x : α, A ≠ some x) :
    A = none := by
  cases A with
  | none => rfl
  | some x => exact absurd rfl (h x)

/-- The canonical map parameter witness for `t_unify_to_pure_add_constraints`. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyToPureAddConstraints_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical final-map parameter witness for
`t_unify_to_pure_add_constraints`. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyToPureAddConstraints_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical existential-map witness for `t_unify_to_pure_add_constraints`. -/
theorem holFmapAsFiniteSupportExistentialWitness_tUnifyToPureAddConstraints_s1
    (s1 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup = s1.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_unify_to_pure_add_constraints`: completing a constraint list
whose last constraint is `(h, t)` splits off a prefix completion and a final
unification step.  HOL's leading binder `s'` is vacuous and shadowed by the
existential `s'`, so it is omitted.  The final map `s''` is named `s2` and the
existential map `s'` is named `s1` in Lean.  The unification model is equal to
HOL's definition for well-formed substitutions only.  Outside t_wfs HOL leaves
t_unify unspecified and Lean makes a choice.  This theorem has no t_wfs premise.
Length note: HOL is 10 lines from the Theorem line through QED (386-395). Lean
is 12 lines (about 1.2x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_unify_to_pure_add_constraints"
  (fmap_as_finite_support_parameters := [s, s2])
  (fmap_as_finite_support_existentials := [s1])]
theorem tUnifyToPureAddConstraints (s : HolFiniteMapExact Nat InferT)
    (h t : InferT) (constraints : List (InferT × InferT))
    (s2 : HolFiniteMapExact Nat InferT)
    (hp : pureAddConstraints s (constraints ++ [(h, t)]) s2) :
    ∃ s1 : HolFiniteMapExact Nat InferT,
      pureAddConstraints s constraints s1 ∧ tUnifyModel s1 h t = some s2 := by
  rcases (pureAddConstraintsAppend s constraints s2 [(h, t)]).mp hp with
    ⟨s1, hpre, hpost⟩
  refine ⟨s1, hpre, ?_⟩
  simp only [pureAddConstraints] at hpost
  rcases hpost with ⟨mid, huni, hnil⟩
  simpa [hnil] using huni

/-- The canonical state-carrier witness for `add_constraint_success2` and
`pure_add_constraints_combine`. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Original `add_constraint_success2`: a constraint succeeds exactly when the
state substitution completes the singleton constraint list and the other state
fields are unchanged.  The constraint model is equal to HOL's definition for
well-formed substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.  This theorem has no t_wfs premise.
Length note: HOL is 11 lines from the Theorem line through QED (397-407). Lean
is 18 lines (about 1.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "add_constraint_success2"
  (fmap_as_finite_support := [subst])]
theorem addConstraintSuccess2 (l : LocErrInfo) (t1 t2 : InferT)
    (st st' : InferState) (x : Unit) :
    (addConstraintModel l t1 t2 st = (.success x, st')) ↔
      x = () ∧ pureAddConstraints st.subst [(t1, t2)] st'.subst ∧
        st'.nextUvar = st.nextUvar ∧ st'.nextId = st.nextId := by
  rw [addConstraintSuccess l t1 t2 st st' x]
  constructor
  · rintro ⟨hx, s, huni, rfl⟩
    refine ⟨hx, ?_, rfl, rfl⟩
    simpa [pureAddConstraints] using huni
  · rintro ⟨hx, hp, hnu, hni⟩
    rcases st with ⟨stNu, stSub, stId⟩
    rcases st' with ⟨st'Nu, st'Sub, st'Id⟩
    simp only at hp hnu hni
    have huni : tUnifyModel stSub t1 t2 = some st'Sub := by
      simpa [pureAddConstraints] using hp
    refine ⟨hx, st'Sub, huni, ?_⟩
    rw [hnu, hni]

/-- Original `pure_add_constraints_combine`: combining two pure constraint
completions through an intermediate state preserves the counter fields.  The
constraint relation is equal to HOL's definition for well-formed substitutions
only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice.  This theorem has no t_wfs premise.  Length note: HOL is 13 lines from
the Theorem line through QED (409-421). Lean is 21 lines (about 1.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_combine"
  (fmap_as_finite_support := [subst])]
theorem pureAddConstraintsCombine (st : InferState)
    (ls : List (InferT × InferT)) (x1 x2 : Nat)
    (ls' : List (InferT × InferT)) (st'' : InferState) (y1 y2 : Nat) :
    (∃ st' : InferState,
      (pureAddConstraints st.subst ls st'.subst ∧
        st'.nextUvar = x1 ∧ st'.nextId = x2) ∧
      (pureAddConstraints st'.subst ls' st''.subst ∧
        y1 = st'.nextUvar ∧ y2 = st'.nextId)) ↔
    pureAddConstraints st.subst (ls ++ ls') st''.subst ∧
      y1 = x1 ∧ y2 = x2 := by
  constructor
  · rintro ⟨st', ⟨hp, hnu1, hni1⟩, hp', hy1, hy2⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (pureAddConstraintsAppend st.subst ls st''.subst ls').mpr
        ⟨st'.subst, hp, hp'⟩
    · rw [hy1, hnu1]
    · rw [hy2, hni1]
  · rintro ⟨hp, hy1, hy2⟩
    rcases (pureAddConstraintsAppend st.subst ls st''.subst ls').mp hp with
      ⟨mid, hpre, hpost⟩
    refine ⟨⟨x1, mid, x2⟩, ⟨hpre, rfl, rfl⟩, ⟨hpost, hy1, hy2⟩⟩

end Flapjack.Compiler.Inference.InferEComplete
