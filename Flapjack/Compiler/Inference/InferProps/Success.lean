module

public import Flapjack.Compiler.Inference.Infer.HOLState
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Unify.Unification
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Success equations for the source inference monad operations. -/
namespace Flapjack.Compiler.Inference.InferProps.Success
open Flapjack.TypeSystemHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

/-- Re-exported canonical codec witness for the `InferState.subst` field. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module relation witness for theorems that traverse `InferState.subst`. -/
theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Canonical codec witness for the existential substitution in
`addConstraintSuccess`. -/
theorem holFmapAsFiniteSupportExistentialWitness_addConstraintSuccess_s
    (s : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup = s.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `infer_st_rewrs`: record updates of the two mutable counters and
the substitution preserve their own fields and the other fields.
Length note: HOL is 12 lines from the Theorem line through QED; Lean is 30
lines (2.5x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_st_rewrs"
  (fmap_as_finite_support := [subst])]
theorem inferStRewrs :
    (∀ st : InferState, ({ st with nextUvar := st.nextUvar } : InferState) = st) ∧
    (∀ st : InferState, ({ st with subst := st.subst } : InferState) = st) ∧
    (∀ (st : InferState) (s : HolFiniteMapExact Nat InferT),
      ({ st with subst := s } : InferState).subst = s) ∧
    (∀ (st : InferState) (s : HolFiniteMapExact Nat InferT),
      ({ st with subst := s } : InferState).nextUvar = st.nextUvar) ∧
    (∀ (st : InferState) (uv : Nat),
      ({ st with nextUvar := uv } : InferState).nextUvar = uv) ∧
    ∀ (st : InferState) (uv : Nat),
      ({ st with nextUvar := uv } : InferState).subst = st.subst := by
  constructor
  · intro st
    cases st
    rfl
  constructor
  · intro st
    cases st
    rfl
  constructor
  · intro st s
    rfl
  constructor
  · intro st s
    rfl
  constructor
  · intro st uv
    rfl
  · intro st uv
    rfl

/-- The recursive source allocation returns consecutive variables and advances
the counter by the requested amount. -/
private theorem freshUvarsRun {ε : Type} (n : Nat) (s : InferState) :
    (freshUvars (ε := ε) n s) =
      (.success ((List.range n).map (fun i => InferT.uvar (s.nextUvar + i))),
       { s with nextUvar := s.nextUvar + n }) := by
  induction n generalizing s with
  | zero => simp [freshUvars, ret]
  | succ n ih =>
    rw [freshUvars]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Flapjack.Translator.Monadic.MonadBase.bind, freshUvar, ih, ret]
    rw [List.range_succ_eq_map]
    simp [List.map_map, Nat.add_comm, Nat.add_left_comm]

/-- Original `n_fresh_uvar_success`: bulk allocation succeeds exactly with the
consecutive fresh variables and the bumped counter.
Length note: HOL is 17 lines from the Theorem line through QED; Lean is 24
lines including the private helper `freshUvarsRun` (1.4x); the theorem is 12. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "n_fresh_uvar_success"]
theorem nFreshUvarSuccess {ε : Type} (n : Nat) (st : InferState)
    (ts : List InferT) (st' : InferState) :
    (freshUvars (ε := ε) n st = (.success ts, st')) ↔
      ts = (List.range n).map (fun k => InferT.uvar (st.nextUvar + k)) ∧
        st' = { st with nextUvar := st.nextUvar + n } := by
  rw [freshUvarsRun]
  constructor
  · intro h
    simp only [Prod.mk.injEq, Exc.success.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Original `add_constraint_success`: a constraint succeeds exactly when the
selected unifier produces a substitution and the state updates to it.
Uses `tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and
Lean makes a choice.
Length note: HOL is 10 lines from the Theorem line through QED; Lean is 21
lines (2.1x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "add_constraint_success"
  (fmap_as_finite_support_relation := [InferState.subst])
  (fmap_as_finite_support_existentials := [s])]
theorem addConstraintSuccess (l : LocErrInfo) (t1 t2 : InferT)
    (st st' : InferState) (x : Unit) :
    (addConstraintModel l t1 t2 st = (.success x, st')) ↔
      x = () ∧ ∃ s : HolFiniteMapExact Nat InferT,
        tUnifyModel st.subst t1 t2 = some s ∧ st' = { st with subst := s } := by
  unfold addConstraintModel
  cases h : tUnifyModel st.subst t1 t2 with
  | none =>
    simp
  | some s =>
    constructor
    · intro heq
      cases heq
      constructor
      · simp
      · exact ⟨s, by simp⟩
    · rintro ⟨hx, s', hs, hst⟩
      simp only [Option.some.injEq] at hs
      cases hs
      cases hx
      rw [hst]

/-- Original `add_constraints_success`: the successful constraint-list equation
in HOL's `add_constraints_success` form.
Uses `tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and
Lean makes a choice.
Length note: HOL is 21 lines from the Theorem line through QED; Lean is 66
lines (3.1x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "add_constraints_success"
  (fmap_as_finite_support := [subst])]
theorem addConstraintsSuccess (l : LocErrInfo) (ts1 ts2 : List InferT)
    (st st' : InferState) (x : Unit) :
    (addConstraintsModel l ts1 ts2 st = (.success x, st')) ↔
      ts1.length = ts2.length ∧ x = () ∧ st.nextUvar = st'.nextUvar ∧
        st.nextId = st'.nextId ∧
        pureAddConstraints st.subst (ts1.zip ts2) st'.subst := by
  induction ts1 generalizing ts2 st st' x with
  | nil =>
    cases ts2 with
    | nil =>
      simp only [addConstraintsModel, ret]
      constructor
      · intro h
        cases h
        simp [pureAddConstraints]
      · rintro ⟨_, hx, hnu, hni, hpure⟩
        have hsub : st.subst = st'.subst := hpure
        cases hx
        cases st
        cases st'
        simp_all
    | cons b bs =>
      simp [addConstraintsModel, failwith]
  | cons a as ih =>
    cases ts2 with
    | nil =>
      simp [addConstraintsModel, failwith]
    | cons b bs =>
      simp only [addConstraintsModel]
      rw [bindSuccess]
      constructor
      · rintro ⟨u, st1, hhead, htail⟩
        rcases (bindSuccess (addConstraintsModel l as bs) (fun _ => ret ())
            st1 x st').1 htail with ⟨vtail, st2, htail', hret⟩
        cases vtail
        cases hret
        rcases (ih bs st1 st' ()).1 htail' with
          ⟨hlen, hx, hnu, hni, hpure⟩
        rcases (addConstraintSuccess l a b st st1 u).1 hhead with
          ⟨_, mid, huni, hst1⟩
        refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
        · simp
        · simpa [hst1] using hnu
        · simpa [hst1] using hni
        · refine ⟨mid, huni, ?_⟩
          have hpure' : pureAddConstraints mid (as.zip bs) st'.subst := by
            simpa only [hst1] using hpure
          exact hpure'
      · rintro ⟨hlen, hx, hnu, hni, hpure⟩
        cases hx
        have hlen' : as.length = bs.length := by simpa using hlen
        simp only [List.zip_cons_cons, pureAddConstraints] at hpure
        rcases hpure with ⟨mid, huni, hpure⟩
        let st1 : InferState := { st with subst := mid }
        refine ⟨(), st1, ?_, ?_⟩
        · apply (addConstraintSuccess l a b st st1 ()).2
          exact ⟨rfl, mid, huni, rfl⟩
        · change bind (addConstraintsModel l as bs) (fun _ => ret ()) st1 =
            (.success x, st')
          rw [bindSuccess]
          have htail : addConstraintsModel l as bs st1 = (.success (), st') := by
            apply (ih bs st1 st' ()).2
            exact ⟨hlen', rfl, by simpa [st1] using hnu,
              by simpa [st1] using hni, by simpa [st1] using hpure⟩
          refine ⟨(), st', htail, ?_⟩
          simp [ret]

/-- Original local `add_constraints_nil2_success` (`inferPropsScript.sml:468`):
constraint completion against an empty right-hand list succeeds exactly for an
empty left-hand list and unchanged state. The constraint models are equal to
HOL's definitions for well-formed substitutions only. Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. Length note: HOL is 7
lines from the Theorem line through QED, Lean is 10 lines (1.4x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "add_constraints_nil2_success"
  (fmap_as_finite_support := [subst])]
theorem addConstraintsNil2Success (l : LocErrInfo) (ts1 : List InferT)
    (st : InferState) (x : Unit) (st' : InferState) :
    (addConstraintsModel l ts1 [] st = (.success x, st')) ↔
      ts1 = [] ∧ st = st' := by
  cases ts1 with
  | nil =>
    cases x
    simp [addConstraintsModel, ret]
  | cons t ts =>
    simp [addConstraintsModel, failwith]

/-- Original local `add_constraints_cons2_success` (`inferPropsScript.sml:476`):
constraint completion against a nonempty right-hand list decomposes into its
head constraint and tail completion. The constraint models are equal to HOL's
definitions for well-formed substitutions only. Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. Length note: HOL is 9
lines from the Theorem line through QED, Lean is 36 lines (about 4.0x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "add_constraints_cons2_success"
  (fmap_as_finite_support := [subst])]
theorem addConstraintsCons2Success (l : LocErrInfo) (ts1 : List InferT)
    (t2 : InferT) (ts2 : List InferT) (st : InferState) (x : Unit)
    (st' : InferState) :
    (addConstraintsModel l ts1 (t2 :: ts2) st = (.success x, st')) ↔
      ∃ (t1 : InferT) (tl1 : List InferT) (st'' : InferState),
        ts1 = t1 :: tl1 ∧
        addConstraintModel l t1 t2 st = (.success (), st'') ∧
        addConstraintsModel l tl1 ts2 st'' = (.success x, st') := by
  cases ts1 with
  | nil =>
    simp [addConstraintsModel, failwith]
  | cons t1 tl1 =>
    simp only [addConstraintsModel]
    constructor
    · intro h
      rw [bindSuccess] at h
      rcases h with ⟨u, st1, hhead, htail⟩
      cases x
      rw [bindSuccess] at htail
      rcases htail with ⟨u2, st2, hcons, hret⟩
      cases u
      cases u2
      simp only [ret, Prod.mk.injEq] at hret
      rcases hret with ⟨_, hst⟩
      cases hst
      exact ⟨t1, tl1, st1, rfl, hhead, hcons⟩
    · rintro ⟨t1', tl1', st1, hts, hhead, htail⟩
      simp only [List.cons.injEq] at hts
      rcases hts with ⟨rfl, rfl⟩
      cases x
      refine ((bindSuccess (addConstraintModel l t1 t2)
        (fun _ => bind (addConstraintsModel l tl1 ts2) (fun _ => ret ()))
        st () st').2 ?_)
      refine ⟨(), st1, hhead, ?_⟩
      exact ((bindSuccess (addConstraintsModel l tl1 ts2)
        (fun _ => ret ()) st1 () st').2 ⟨(), st', htail, rfl⟩)

end Flapjack.Compiler.Inference.InferProps.Success
