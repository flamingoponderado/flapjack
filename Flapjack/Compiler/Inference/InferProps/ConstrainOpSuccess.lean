module

public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.SuccessEqns
public import Flapjack.Compiler.Inference.InferProps.Keeps

@[expose] public section

/-! The success-equation inversion rule for primitive-operator constraints. -/
namespace Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString
  Flapjack.Translator.Monadic.MonadBase
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.Core
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify

macro "close_op_fail" : tactic =>
  `(tactic| simp only [constrainOpModel, Core.opSimpleConstraints, failwith,
      reduceCtorEq, and_false, false_and, exists_false, or_false,
      false_or, List.cons.injEq, List.nil_eq, eq_self_iff_true,
      true_and, ↓reduceIte, Prod.mk.injEq])

/-- Same-module relation witness for the `InferState.subst` field. -/
theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential-map witness for `s1`. -/
theorem holFmapAsFiniteSupportExistentialWitness_constrainOpSuccess_s1
    (s1 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup = s1.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- Same-module existential-map witness for `s2`. -/
theorem holFmapAsFiniteSupportExistentialWitness_constrainOpSuccess_s2
    (s2 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup = s2.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Same-module existential-map witness for `s3`. -/
theorem holFmapAsFiniteSupportExistentialWitness_constrainOpSuccess_s3
    (s3 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).lookup = s3.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).finiteSupport =
        s3.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3) = s3 := by
  cases s3
  exact ⟨rfl, rfl, rfl⟩

/-- Same-module existential-map witness for `s4`. -/
theorem holFmapAsFiniteSupportExistentialWitness_constrainOpSuccess_s4
    (s4 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s4)).lookup = s4.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s4)).finiteSupport =
        s4.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s4) = s4 := by
  cases s4
  exact ⟨rfl, rfl, rfl⟩

/-- Same-module existential-map witness for `s5`. -/
theorem holFmapAsFiniteSupportExistentialWitness_constrainOpSuccess_s5
    (s5 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s5)).lookup = s5.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s5)).finiteSupport =
        s5.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s5) = s5 := by
  cases s5
  exact ⟨rfl, rfl, rfl⟩

private theorem ignoreBindRet {state value result error : Type}
    (f : M state value error) (r : result) :
    ignoreBind f (ret (state := state) (exception := error) r) =
      bind f (fun (_ : value) => ret (state := state) (exception := error) r) := by
  funext s
  cases h : f s with
  | mk outcome st =>
    cases outcome with
    | success _ => rfl
    | failure _ => rfl

private theorem pureAddConstraints1 (s : HolFiniteMapExact Nat InferT)
    (a b : InferT) (s' : HolFiniteMapExact Nat InferT) :
    pureAddConstraints s [(a, b)] s' ↔ tUnifyModel s a b = some s' := by
  simp [pureAddConstraints]

private theorem pureAddConstraints2 (s : HolFiniteMapExact Nat InferT)
    (a1 b1 a2 b2 : InferT) (s' : HolFiniteMapExact Nat InferT) :
    pureAddConstraints s [(a1, b1), (a2, b2)] s' ↔
      ∃ m1, tUnifyModel s a1 b1 = some m1 ∧ tUnifyModel m1 a2 b2 = some s' := by
  simp [pureAddConstraints]

private theorem pureAddConstraints3 (s : HolFiniteMapExact Nat InferT)
    (a1 b1 a2 b2 a3 b3 : InferT) (s' : HolFiniteMapExact Nat InferT) :
    pureAddConstraints s [(a1, b1), (a2, b2), (a3, b3)] s' ↔
      ∃ m1 m2, tUnifyModel s a1 b1 = some m1 ∧
        tUnifyModel m1 a2 b2 = some m2 ∧ tUnifyModel m2 a3 b3 = some s' := by
  simp [pureAddConstraints]

private theorem pureAddConstraints5 (s : HolFiniteMapExact Nat InferT)
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : InferT)
    (s' : HolFiniteMapExact Nat InferT) :
    pureAddConstraints s [(a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)] s' ↔
      ∃ m1 m2 m3 m4, tUnifyModel s a1 b1 = some m1 ∧
        tUnifyModel m1 a2 b2 = some m2 ∧ tUnifyModel m2 a3 b3 = some m3 ∧
        tUnifyModel m3 a4 b4 = some m4 ∧ tUnifyModel m4 a5 b5 = some s' := by
  simp [pureAddConstraints]

private theorem length1_eq {α : Type} (ts : List α) (h : ts.length = 1) :
    ∃ t1, ts = [t1] := by
  cases ts with
  | nil => simp at h
  | cons t1 ts =>
    cases ts with
    | nil => exact ⟨t1, rfl⟩
    | cons t2 ts => simp at h

private theorem length2_eq {α : Type} (ts : List α) (h : ts.length = 2) :
    ∃ t1 t2, ts = [t1, t2] := by
  cases ts with
  | nil => simp at h
  | cons t1 ts =>
    cases ts with
    | nil => simp at h
    | cons t2 ts =>
      cases ts with
      | nil => exact ⟨t1, t2, rfl⟩
      | cons t3 ts => simp at h

private theorem length3_eq {α : Type} (ts : List α) (h : ts.length = 3) :
    ∃ t1 t2 t3, ts = [t1, t2, t3] := by
  cases ts with
  | nil => simp at h
  | cons t1 ts =>
    cases ts with
    | nil => simp at h
    | cons t2 ts =>
      cases ts with
      | nil => simp at h
      | cons t3 ts =>
        cases ts with
        | nil => exact ⟨t1, t2, t3, rfl⟩
        | cons t4 ts => simp at h

private theorem length5_eq {α : Type} (ts : List α) (h : ts.length = 5) :
    ∃ t1 t2 t3 t4 t5, ts = [t1, t2, t3, t4, t5] := by
  cases ts with
  | nil => simp at h
  | cons t1 ts =>
    cases ts with
    | nil => simp at h
    | cons t2 ts =>
      cases ts with
      | nil => simp at h
      | cons t3 ts =>
        cases ts with
        | nil => simp at h
        | cons t4 ts =>
          cases ts with
          | nil => simp at h
          | cons t5 ts =>
            cases ts with
            | nil => exact ⟨t1, t2, t3, t4, t5, rfl⟩
            | cons t6 ts => simp at h

private theorem constrainStep (l : LocErrInfo) (a b r : InferT)
    (st : InferState) (v : InferT) (st' : InferState) :
    ignoreBind (addConstraintModel l a b) (ret r) st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (s1 : HolFiniteMapExact Nat InferT),
        tUnifyModel st.subst a b = some s1 ∧
          st' = { st with subst := s1 } ∧ r = v := by
  rw [ignoreBindSuccess]
  simp only [addConstraintSuccess, retSuccess]
  constructor
  · rintro ⟨v', st'', hstep, hrv, hst'⟩
    rcases hstep with ⟨-, s, huni, hst''⟩
    refine ⟨s, huni, ?_, hrv⟩
    rw [← hst']
    exact hst''
  · rintro ⟨s1, huni, hst', hrv⟩
    refine ⟨(), st', ⟨trivial, s1, huni, ?_⟩, hrv, rfl⟩
    exact hst'

private theorem constrainStep2 (l : LocErrInfo)
    (a1 b1 a2 b2 r : InferT) (st : InferState) (v : InferT) (st' : InferState) :
    ignoreBind (addConstraintModel l a1 b1)
        (ignoreBind (addConstraintModel l a2 b2) (ret r)) st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (s1 s2 : HolFiniteMapExact Nat InferT),
        tUnifyModel st.subst a1 b1 = some s1 ∧
          tUnifyModel s1 a2 b2 = some s2 ∧
          st' = { st with subst := s2 } ∧ r = v := by
  rw [ignoreBindSuccess]
  simp only [addConstraintSuccess, constrainStep]
  constructor
  · rintro ⟨v', st'', houter, s2, h2, hst', hr⟩
    rcases houter with ⟨-, s1, h1, hst''⟩
    refine ⟨s1, s2, h1, ?_, ?_, hr⟩
    · simpa [hst''] using h2
    · rw [hst', hst'']
  · rintro ⟨s1, s2, h1, h2, hst', hr⟩
    refine ⟨(), { st with subst := s1 }, ?_, ?_⟩
    · refine ⟨trivial, s1, h1, rfl⟩
    · refine ⟨s2, ?_, ?_, hr⟩
      · simpa using h2
      · rw [hst']

private theorem freshConstrainStepId (l : LocErrInfo) (a : InferT)
    (b : InferT → InferT) (st : InferState) (v : InferT) (st' : InferState) :
    bind (freshUvar (ε := Option Locs × MlString))
        (fun r => ignoreBind (addConstraintModel l a (b r)) (ret r)) st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (st'' : InferState) (s1 : HolFiniteMapExact Nat InferT),
        freshUvar (ε := Option Locs × MlString) st =
            ((.success v : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst a (b v) = some s1 ∧
          st' = { st'' with subst := s1 } := by
  rw [bindSuccess]
  constructor
  · rintro ⟨r, st'', hfresh, hstep⟩
    rcases (constrainStep l a (b r) r st'' v st').1 hstep with ⟨s1, huni, hst', hrv⟩
    refine ⟨st'', s1, ?_, ?_, hst'⟩
    · rw [← hrv]
      exact hfresh
    · simpa [hrv] using huni
  · rintro ⟨st'', s1, hfresh, huni, hst'⟩
    refine ⟨v, st'', hfresh, ?_⟩
    apply (constrainStep l a (b v) v st'' v st').2
    exact ⟨s1, huni, hst', rfl⟩

private theorem freshConstrainStep (l : LocErrInfo) (a : InferT)
    (b : InferT → InferT) (res : InferT → InferT)
    (st : InferState) (v : InferT) (st' : InferState) :
    bind (freshUvar (ε := Option Locs × MlString))
        (fun r => ignoreBind (addConstraintModel l a (b r)) (ret (res r))) st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (uvar : InferT) (st'' : InferState)
        (s1 : HolFiniteMapExact Nat InferT),
        freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst a (b uvar) = some s1 ∧
          st' = { st'' with subst := s1 } ∧ res uvar = v := by
  rw [bindSuccess]
  constructor
  · rintro ⟨r, st'', hfresh, hstep⟩
    rcases (constrainStep l a (b r) (res r) st'' v st').1 hstep with
      ⟨s1, huni, hst', hrv⟩
    exact ⟨r, st'', s1, hfresh, huni, hst', hrv⟩
  · rintro ⟨uvar, st'', s1, hfresh, huni, hst', hrv⟩
    refine ⟨uvar, st'', hfresh, ?_⟩
    exact (constrainStep l a (b uvar) (res uvar) st'' v st').2
      ⟨s1, huni, hst', hrv⟩

private theorem freshConstrainStep2Id (l : LocErrInfo)
    (a1 : InferT) (b1 : InferT → InferT) (a2 : InferT) (b2 : InferT → InferT)
    (st : InferState) (v : InferT) (st' : InferState) :
    bind (freshUvar (ε := Option Locs × MlString))
        (fun r => ignoreBind (addConstraintModel l a1 (b1 r))
          (ignoreBind (addConstraintModel l a2 (b2 r)) (ret r))) st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (st'' : InferState) (s1 s2 : HolFiniteMapExact Nat InferT),
        freshUvar (ε := Option Locs × MlString) st =
            ((.success v : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst a1 (b1 v) = some s1 ∧
          tUnifyModel s1 a2 (b2 v) = some s2 ∧
          st' = { st'' with subst := s2 } := by
  rw [bindSuccess]
  constructor
  · rintro ⟨r, st'', hfresh, hstep⟩
    rcases (constrainStep2 l a1 (b1 r) a2 (b2 r) r st'' v st').1 hstep with
      ⟨s1, s2, h1, h2, hst', hrv⟩
    refine ⟨st'', s1, s2, ?_, ?_, ?_, hst'⟩
    · rw [← hrv]
      exact hfresh
    · simpa [hrv] using h1
    · simpa [hrv] using h2
  · rintro ⟨st'', s1, s2, hfresh, h1, h2, hst'⟩
    refine ⟨v, st'', hfresh, ?_⟩
    exact (constrainStep2 l a1 (b1 v) a2 (b2 v) v st'' v st').2
      ⟨s1, s2, h1, h2, hst', rfl⟩

private theorem freshConstrainStep2 (l : LocErrInfo)
    (a1 : InferT) (b1 : InferT → InferT) (a2 : InferT) (b2 : InferT → InferT)
    (res : InferT → InferT) (st : InferState) (v : InferT) (st' : InferState) :
    bind (freshUvar (ε := Option Locs × MlString))
        (fun r => ignoreBind (addConstraintModel l a1 (b1 r))
          (ignoreBind (addConstraintModel l a2 (b2 r)) (ret (res r)))) st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (uvar : InferT) (st'' : InferState)
        (s1 s2 : HolFiniteMapExact Nat InferT),
        freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst a1 (b1 uvar) = some s1 ∧
          tUnifyModel s1 a2 (b2 uvar) = some s2 ∧
          st' = { st'' with subst := s2 } ∧ res uvar = v := by
  rw [bindSuccess]
  constructor
  · rintro ⟨r, st'', hfresh, hstep⟩
    rcases (constrainStep2 l a1 (b1 r) a2 (b2 r) (res r) st'' v st').1 hstep with
      ⟨s1, s2, h1, h2, hst', hrv⟩
    exact ⟨r, st'', s1, s2, hfresh, h1, h2, hst', hrv⟩
  · rintro ⟨uvar, st'', s1, s2, hfresh, h1, h2, hst', hrv⟩
    refine ⟨uvar, st'', hfresh, ?_⟩
    exact (constrainStep2 l a1 (b1 uvar) a2 (b2 uvar) (res uvar) st'' v st').2
      ⟨s1, s2, h1, h2, hst', hrv⟩

private theorem simpleSuccess (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (v : InferT) (st' : InferState)
    (args : List InferT) (result : InferT)
    (hsimple : Core.opSimpleConstraints op = (true, args, result)) :
    constrainOpModel l op ts st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ts.length = args.length ∧
        ∃ mid : HolFiniteMapExact Nat InferT,
          pureAddConstraints st.subst (ts.zip args) mid ∧
          st' = { st with subst := mid } ∧ result = v := by
  unfold constrainOpModel
  simp only [hsimple, ↓reduceIte]
  by_cases hlen : ts.length = args.length
  · have hbne : (ts.length != args.length) = false := by simp [hlen]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    rw [ignoreBindSuccess]
    simp only [addConstraintsSuccess, retSuccess]
    constructor
    · rintro ⟨v', st'', hfam, hret, hst, hun, hid, hpure⟩
      rcases hfam with ⟨hlen', -, hnu, hni, hpure⟩
      refine ⟨hlen', st'.subst, ?_, ?_, hret⟩
      · simpa using hpure
      · cases st
        cases st'
        simp_all
    · rintro ⟨hlen', mid, hpure, hst, hv⟩
      refine ⟨(), st', ?_, hv, rfl⟩
      refine ⟨hlen', trivial, ?_, ?_, ?_⟩
      · simp [hst]
      · simp [hst]
      · simpa [hst] using hpure
  · simp [hlen, failwith]

private theorem simpleSuccess1 (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (v : InferT) (st' : InferState)
    (a result : InferT)
    (hsimple : Core.opSimpleConstraints op = (true, [a], result)) :
    constrainOpModel l op ts st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        ts = [t1] ∧ tUnifyModel st.subst t1 a = some s1 ∧
          st' = { st with subst := s1 } ∧ result = v := by
  rw [simpleSuccess l op ts st v st' [a] result hsimple]
  constructor
  · rintro ⟨hlen, mid, hpure, hst, hv⟩
    rcases length1_eq ts hlen with ⟨t1, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, pureAddConstraints1] at hpure
    exact ⟨t1, mid, rfl, hpure, hst, hv⟩
  · rintro ⟨t1, s1, rfl, huni, hst, hv⟩
    refine ⟨by simp, s1, ?_, hst, hv⟩
    simpa [pureAddConstraints1] using huni

private theorem simpleSuccess2 (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (v : InferT) (st' : InferState)
    (a1 a2 result : InferT)
    (hsimple : Core.opSimpleConstraints op = (true, [a1, a2], result)) :
    constrainOpModel l op ts st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t2 : InferT)
        (s2 : HolFiniteMapExact Nat InferT),
        ts = [t1, t2] ∧ tUnifyModel st.subst t1 a1 = some s1 ∧
          tUnifyModel s1 t2 a2 = some s2 ∧
          st' = { st with subst := s2 } ∧ result = v := by
  rw [simpleSuccess l op ts st v st' [a1, a2] result hsimple]
  constructor
  · rintro ⟨hlen, mid, hpure, hst, hv⟩
    rcases length2_eq ts hlen with ⟨t1, t2, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, pureAddConstraints2] at hpure
    rcases hpure with ⟨s1, h1, h2⟩
    exact ⟨t1, s1, t2, mid, rfl, h1, h2, hst, hv⟩
  · rintro ⟨t1, s1, t2, s2, rfl, h1, h2, hst, hv⟩
    refine ⟨by simp, s2, ?_, hst, hv⟩
    simp only [List.zip_cons_cons, List.zip_nil_right]
    rw [pureAddConstraints2]
    exact ⟨s1, h1, h2⟩

private theorem simpleSuccess3 (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (v : InferT) (st' : InferState)
    (a1 a2 a3 result : InferT)
    (hsimple : Core.opSimpleConstraints op = (true, [a1, a2, a3], result)) :
    constrainOpModel l op ts st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t2 : InferT)
        (s2 : HolFiniteMapExact Nat InferT) (t3 : InferT)
        (s3 : HolFiniteMapExact Nat InferT),
        ts = [t1, t2, t3] ∧ tUnifyModel st.subst t1 a1 = some s1 ∧
          tUnifyModel s1 t2 a2 = some s2 ∧ tUnifyModel s2 t3 a3 = some s3 ∧
          st' = { st with subst := s3 } ∧ result = v := by
  rw [simpleSuccess l op ts st v st' [a1, a2, a3] result hsimple]
  constructor
  · rintro ⟨hlen, mid, hpure, hst, hv⟩
    rcases length3_eq ts hlen with ⟨t1, t2, t3, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, pureAddConstraints3] at hpure
    rcases hpure with ⟨s1, s2, h1, h2, h3⟩
    exact ⟨t1, s1, t2, s2, t3, mid, rfl, h1, h2, h3, hst, hv⟩
  · rintro ⟨t1, s1, t2, s2, t3, s3, rfl, h1, h2, h3, hst, hv⟩
    refine ⟨by simp, s3, ?_, hst, hv⟩
    simp only [List.zip_cons_cons, List.zip_nil_right]
    rw [pureAddConstraints3]
    exact ⟨s1, s2, h1, h2, h3⟩

private theorem simpleSuccess5 (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (v : InferT) (st' : InferState)
    (a1 a2 a3 a4 a5 result : InferT)
    (hsimple : Core.opSimpleConstraints op = (true, [a1, a2, a3, a4, a5], result)) :
    constrainOpModel l op ts st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      ∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t2 : InferT)
        (s2 : HolFiniteMapExact Nat InferT) (t3 : InferT)
        (s3 : HolFiniteMapExact Nat InferT) (t4 : InferT)
        (s4 : HolFiniteMapExact Nat InferT) (t5 : InferT)
        (s5 : HolFiniteMapExact Nat InferT),
        ts = [t1, t2, t3, t4, t5] ∧
          tUnifyModel st.subst t1 a1 = some s1 ∧
          tUnifyModel s1 t2 a2 = some s2 ∧ tUnifyModel s2 t3 a3 = some s3 ∧
          tUnifyModel s3 t4 a4 = some s4 ∧ tUnifyModel s4 t5 a5 = some s5 ∧
          st' = { st with subst := s5 } ∧ result = v := by
  rw [simpleSuccess l op ts st v st' [a1, a2, a3, a4, a5] result hsimple]
  constructor
  · rintro ⟨hlen, mid, hpure, hst, hv⟩
    rcases length5_eq ts hlen with ⟨t1, t2, t3, t4, t5, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, pureAddConstraints5] at hpure
    rcases hpure with ⟨s1, s2, s3, s4, h1, h2, h3, h4, h5⟩
    exact ⟨t1, s1, t2, s2, t3, s3, t4, s4, t5, mid,
      rfl, h1, h2, h3, h4, h5, hst, hv⟩
  · rintro ⟨t1, s1, t2, s2, t3, s3, t4, s4, t5, s5, rfl,
      h1, h2, h3, h4, h5, hst, hv⟩
    refine ⟨by simp, s5, ?_, hst, hv⟩
    simp only [List.zip_cons_cons, List.zip_nil_right]
    rw [pureAddConstraints5]
    exact ⟨s1, s2, s3, s4, h1, h2, h3, h4, h5⟩

/-- Original `constrain_op_success`: the expanded success-equation inversion
rule of the primitive-operator constraint. Equal to HOL's definition for
well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a choice.
Length note: HOL's computed `val`/theorem is 15 lines (539-553) and the Lean
file totals 1054 lines including all helpers and the explicit 33-disjunct
expansion (about 70x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_success" 552
  (fmap_as_finite_support_relation := [InferState.subst])
  (fmap_as_finite_support_existentials := [s1, s2, s3, s4, s5])]
theorem constrainOpSuccess (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (v : InferT) (st' : InferState) :
    constrainOpModel l op ts st =
        ((.success v : Exc InferT (Option Locs × MlString)), st') ↔
      (∃ (a : Arith) (p : PrimType),
        op = .arith a p ∧
          (fun (arg : Bool × List InferT × InferT) =>
            let (simple, opArgTs, opRetT) := arg
            if simple then
              if ts.length ≠ opArgTs.length then
                failwith (state := InferState) (value := InferT)
                  (error := MlString) l
                  (Core.opNArgsMessage (.arith a p) ts.length) st
              else
                bind (addConstraintsModel l ts opArgTs)
                  (fun (_ : Unit) =>
                    ret (state := InferState) (value := InferT)
                      (exception := Option Locs × MlString) opRetT) st
            else
              failwith (state := InferState) (value := InferT)
                (error := MlString) l (ofString "Type mismatch") st)
          (match TypeSystemHOL.supportedArith a p with
            | none => (false, ([] : List InferT), (InferT.app [] 1))
            | some arity =>
              let t : InferT := .app [] (Core.tNumOf p)
              (true, List.replicate arity t, t)) =
          ((.success v : Exc InferT (Option Locs × MlString)), st')) ∨
      (∃ (p p0 : PrimType) (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .fromTo p p0 ∧ TypeSystemHOL.supportedConversion p p0 ∧
          ts = [t1] ∧
          tUnifyModel st.subst t1 (.app [] (Core.tNumOf p)) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] (Core.tNumOf p0) = v) ∨
      (∃ (w : WordSize) (sh : Shift) (n : Nat) (t1 : InferT)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .shift w sh n ∧ ts = [t1] ∧
          tUnifyModel st.subst t1 v = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] (Core.wordTc w) = v) ∨
      (∃ (t1 t2 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .equality ∧ ts = [t1, t2] ∧
          tUnifyModel st.subst t1 t2 = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] 1 = v) ∨
      (∃ (t : Test) (p : PrimType) (t1 : InferT)
          (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT),
        op = .test t p ∧ TypeSystemHOL.supportedTest t p ∧
          ts = [t1, t1'] ∧
          tUnifyModel st.subst t1 (.app [] (Core.tNumOf p)) = some s1 ∧
          tUnifyModel s1 t1' (.app [] (Core.tNumOf p)) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 1 = v) ∨
      (∃ (t1 t2 : InferT) (st'' : InferState)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .opapp ∧ ts = [t1, t2] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success v : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [t2, v] 4) = some s1 ∧
          st' = { st'' with subst := s1 }) ∨
      (∃ (t1 t2 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .opassign ∧ ts = [t1, t2] ∧
          tUnifyModel st.subst t1 (.app [t2] 7) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] 9 = v) ∨
      (∃ (t : InferT), op = .opref ∧ ts = [t] ∧ .app [t] 7 = v ∧ st = st') ∨
      (∃ (t1 : InferT) (st'' : InferState)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .opderef ∧ ts = [t1] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success v : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [v] 7) = some s1 ∧
          st' = { st'' with subst := s1 }) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT),
        op = .aw8alloc ∧ ts = [t1, t1'] ∧
          tUnifyModel st.subst t1 (.app [] 5) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 12) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 13 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT),
        op = .aw8sub ∧ ts = [t1, t1'] ∧
          tUnifyModel st.subst t1 (.app [] 13) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 12 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .aw8length ∧ ts = [t1] ∧
          tUnifyModel st.subst t1 (.app [] 13) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] 5 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT) (t1'' : InferT)
          (s3 : HolFiniteMapExact Nat InferT),
        op = .aw8update ∧ ts = [t1, t1', t1''] ∧
          tUnifyModel st.subst t1 (.app [] 13) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          tUnifyModel s2 t1'' (.app [] 12) = some s3 ∧
          st' = { st with subst := s3 } ∧ .app [] 9 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT) (t1'' : InferT)
          (s3 : HolFiniteMapExact Nat InferT),
        op = .copyStrStr ∧ ts = [t1, t1', t1''] ∧
          tUnifyModel st.subst t1 v = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          tUnifyModel s2 t1'' (.app [] 5) = some s3 ∧
          st' = { st with subst := s3 } ∧ .app [] 8 = v) ∨
      (∃ (t1 : InferT), ∃ (s1 : HolFiniteMapExact Nat InferT),
        ∃ (t1' : InferT), ∃ (s2 : HolFiniteMapExact Nat InferT),
        ∃ (t1'' : InferT), ∃ (s3 : HolFiniteMapExact Nat InferT),
        ∃ (t1_4 : InferT), ∃ (s4 : HolFiniteMapExact Nat InferT),
        ∃ (t1_5 : InferT), ∃ (s5 : HolFiniteMapExact Nat InferT),
        op = .copyStrAw8 ∧ ts = [t1, t1', t1'', t1_4, t1_5] ∧
          tUnifyModel st.subst t1 (.app [] 8) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          tUnifyModel s2 t1'' (.app [] 5) = some s3 ∧
          tUnifyModel s3 t1_4 (.app [] 13) = some s4 ∧
          tUnifyModel s4 t1_5 (.app [] 5) = some s5 ∧
          st' = { st with subst := s5 } ∧ .app [] 9 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT) (t1'' : InferT)
          (s3 : HolFiniteMapExact Nat InferT),
        op = .copyAw8Str ∧ ts = [t1, t1', t1''] ∧
          tUnifyModel st.subst t1 (.app [] 13) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          tUnifyModel s2 t1'' (.app [] 5) = some s3 ∧
          st' = { st with subst := s3 } ∧ .app [] 8 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT) (t1'' : InferT)
          (s3 : HolFiniteMapExact Nat InferT) (t1_4 : InferT)
          (s4 : HolFiniteMapExact Nat InferT) (t1_5 : InferT)
          (s5 : HolFiniteMapExact Nat InferT),
        op = .copyAw8Aw8 ∧ ts = [t1, t1', t1'', t1_4, t1_5] ∧
          tUnifyModel st.subst t1 (.app [] 13) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          tUnifyModel s2 t1'' (.app [] 5) = some s3 ∧
          tUnifyModel s3 t1_4 (.app [] 13) = some s4 ∧
          tUnifyModel s4 t1_5 (.app [] 5) = some s5 ∧
          st' = { st with subst := s5 } ∧ .app [] 9 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .implode ∧ ts = [t1] ∧
          tUnifyModel st.subst t1 (.app [.app [] 2] 6) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] 8 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .explode ∧ ts = [t1] ∧
          tUnifyModel st.subst t1 (.app [] 8) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [.app [] 2] 6 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT),
        op = .strsub ∧ ts = [t1, t1'] ∧
          tUnifyModel st.subst t1 (.app [] 8) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 2 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .strlen ∧ ts = [t1] ∧
          tUnifyModel st.subst t1 (.app [] 8) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] 5 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .strcat ∧ ts = [t1] ∧
          tUnifyModel st.subst t1 (.app [v] 6) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [] 8 = v) ∨
      (∃ (t1 : InferT) (uvar : InferT) (st'' : InferState)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .vfromList ∧ ts = [t1] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [uvar] 6) = some s1 ∧
          st' = { st'' with subst := s1 } ∧ .app [uvar] 10 = v) ∨
      (∃ (t1 t2 : InferT) (st'' : InferState)
          (s1 s2 : HolFiniteMapExact Nat InferT),
        op = .vsub ∧ ts = [t1, t2] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success v : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [v] 10) = some s1 ∧
          tUnifyModel s1 t2 (.app [] 5) = some s2 ∧
          st' = { st'' with subst := s2 }) ∨
      (∃ (t1 : InferT) (uvar : InferT) (st'' : InferState)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .vlength ∧ ts = [t1] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [uvar] 10) = some s1 ∧
          st' = { st'' with subst := s1 } ∧ .app [] 5 = v) ∨
      (∃ (t1 t2 : InferT) (s1 : HolFiniteMapExact Nat InferT),
        op = .aalloc ∧ ts = [t1, t2] ∧
          tUnifyModel st.subst t1 (.app [] 5) = some s1 ∧
          st' = { st with subst := s1 } ∧ .app [t2] 0 = v) ∨
      (∃ (t1 : InferT) (uvar : InferT) (st'' : InferState)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .aallocEmpty ∧ ts = [t1] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [] 9) = some s1 ∧
          st' = { st'' with subst := s1 } ∧ .app [uvar] 0 = v) ∨
      (∃ (t1 t2 : InferT) (st'' : InferState)
          (s1 s2 : HolFiniteMapExact Nat InferT),
        op = .asub ∧ ts = [t1, t2] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success v : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [v] 0) = some s1 ∧
          tUnifyModel s1 t2 (.app [] 5) = some s2 ∧
          st' = { st'' with subst := s2 }) ∨
      (∃ (t1 : InferT) (uvar : InferT) (st'' : InferState)
          (s1 : HolFiniteMapExact Nat InferT),
        op = .alength ∧ ts = [t1] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 (.app [uvar] 0) = some s1 ∧
          st' = { st'' with subst := s1 } ∧ .app [] 5 = v) ∨
      (∃ (t1 t2 t3 : InferT)
          (s1 s2 : HolFiniteMapExact Nat InferT),
        op = .aupdate ∧ ts = [t1, t2, t3] ∧
          tUnifyModel st.subst t1 (.app [t3] 0) = some s1 ∧
          tUnifyModel s1 t2 (.app [] 5) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 9 = v) ∨
      (∃ (t1 t2 : InferT) (uvar : InferT) (st'' : InferState)
          (s1 s2 : HolFiniteMapExact Nat InferT),
        op = .listAppend ∧ ts = [t1, t2] ∧
          freshUvar (ε := Option Locs × MlString) st =
            ((.success uvar : Exc InferT (Option Locs × MlString)), st'') ∧
          tUnifyModel st''.subst t1 v = some s1 ∧
          tUnifyModel s1 t2 v = some s2 ∧
          st' = { st'' with subst := s2 } ∧ .app [uvar] 6 = v) ∨
      (∃ (t1 : InferT) (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT),
        op = .configGC ∧ ts = [t1, t1'] ∧
          tUnifyModel st.subst t1 (.app [] 5) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 5) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 9 = v) ∨
      (∃ (m : MlString) (t1 : InferT)
          (s1 : HolFiniteMapExact Nat InferT) (t1' : InferT)
          (s2 : HolFiniteMapExact Nat InferT),
        op = .ffi m ∧ ts = [t1, t1'] ∧
          tUnifyModel st.subst t1 (.app [] 8) = some s1 ∧
          tUnifyModel s1 t1' (.app [] 13) = some s2 ∧
          st' = { st with subst := s2 } ∧ .app [] 9 = v) := by
  cases op
  case equality =>
    cases ts with
    | nil =>
      close_op_fail
    | cons a ts1 =>
      cases ts1 with
      | nil =>
        close_op_fail
      | cons b ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [constrainStep l a b (.app [] 1) st v st']
        | cons c ts3 =>
          close_op_fail
  case fromTo p p0 =>
    cases h : TypeSystemHOL.supportedConversion p p0 with
    | false =>
      simp [constrainOpModel, Core.opSimpleConstraints, h, failwith]
    | true =>
      have hsimple : Core.opSimpleConstraints (.fromTo p p0) =
          (true, [.app [] (Core.tNumOf p)], .app [] (Core.tNumOf p0)) := by
        simp [Core.opSimpleConstraints, h]
      rw [simpleSuccess1 l (.fromTo p p0) ts st v st'
        (.app [] (Core.tNumOf p)) (.app [] (Core.tNumOf p0)) hsimple]
      simp [h]
  case test t p =>
    cases h : TypeSystemHOL.supportedTest t p with
    | false =>
      simp [constrainOpModel, Core.opSimpleConstraints, h, failwith]
    | true =>
      have hsimple : Core.opSimpleConstraints (.test t p) =
          (true, [.app [] (Core.tNumOf p), .app [] (Core.tNumOf p)],
            .app [] 1) := by
        simp [Core.opSimpleConstraints, h]
      rw [simpleSuccess2 l (.test t p) ts st v st'
        (.app [] (Core.tNumOf p)) (.app [] (Core.tNumOf p)) (.app [] 1) hsimple]
      simp [h]
  case shift w sh n =>
    have hsimple : Core.opSimpleConstraints (.shift w sh n) =
        (true, [.app [] (Core.wordTc w)], .app [] (Core.wordTc w)) := rfl
    rw [simpleSuccess1 l (.shift w sh n) ts st v st'
      (.app [] (Core.wordTc w)) (.app [] (Core.wordTc w)) hsimple]
    simp
    constructor
    · rintro ⟨t1, ht, s1, huni, hst, hv⟩
      refine ⟨t1, ht, s1, ?_, hst, hv⟩
      simpa [hv] using huni
    · rintro ⟨t1, ht, s1, huni, hst, hv⟩
      refine ⟨t1, ht, s1, ?_, hst, hv⟩
      simpa [hv] using huni
  case aw8alloc =>
    have hsimple : Core.opSimpleConstraints .aw8alloc =
        (true, [.app [] 5, .app [] 12], .app [] 13) := rfl
    rw [simpleSuccess2 l .aw8alloc ts st v st' (.app [] 5) (.app [] 12)
      (.app [] 13) hsimple]
    simp
  case aw8sub =>
    have hsimple : Core.opSimpleConstraints .aw8sub =
        (true, [.app [] 13, .app [] 5], .app [] 12) := rfl
    rw [simpleSuccess2 l .aw8sub ts st v st' (.app [] 13) (.app [] 5)
      (.app [] 12) hsimple]
    simp
  case aw8length =>
    have hsimple : Core.opSimpleConstraints .aw8length =
        (true, [.app [] 13], .app [] 5) := rfl
    rw [simpleSuccess1 l .aw8length ts st v st' (.app [] 13) (.app [] 5) hsimple]
    simp
  case aw8update =>
    have hsimple : Core.opSimpleConstraints .aw8update =
        (true, [.app [] 13, .app [] 5, .app [] 12], .app [] 9) := rfl
    rw [simpleSuccess3 l .aw8update ts st v st' (.app [] 13) (.app [] 5)
      (.app [] 12) (.app [] 9) hsimple]
    simp
  case copyStrStr =>
    have hsimple : Core.opSimpleConstraints .copyStrStr =
        (true, [.app [] 8, .app [] 5, .app [] 5], .app [] 8) := rfl
    rw [simpleSuccess3 l .copyStrStr ts st v st' (.app [] 8) (.app [] 5)
      (.app [] 5) (.app [] 8) hsimple]
    simp
    constructor
    · rintro ⟨t1, s1, t2, s2, t3, ht, h1, h2, s3, h3, hst, hv⟩
      refine ⟨t1, s1, t2, s2, t3, ht, ?_, h2, s3, h3, hst, hv⟩
      simpa [hv] using h1
    · rintro ⟨t1, s1, t2, s2, t3, ht, h1, h2, s3, h3, hst, hv⟩
      refine ⟨t1, s1, t2, s2, t3, ht, ?_, h2, s3, h3, hst, hv⟩
      simpa [hv] using h1
  case copyStrAw8 =>
    have hsimple : Core.opSimpleConstraints .copyStrAw8 =
        (true, [.app [] 8, .app [] 5, .app [] 5, .app [] 13, .app [] 5],
          .app [] 9) := rfl
    rw [simpleSuccess5 l .copyStrAw8 ts st v st' (.app [] 8) (.app [] 5)
      (.app [] 5) (.app [] 13) (.app [] 5) (.app [] 9) hsimple]
    simp
  case copyAw8Str =>
    have hsimple : Core.opSimpleConstraints .copyAw8Str =
        (true, [.app [] 13, .app [] 5, .app [] 5], .app [] 8) := rfl
    rw [simpleSuccess3 l .copyAw8Str ts st v st' (.app [] 13) (.app [] 5)
      (.app [] 5) (.app [] 8) hsimple]
    simp
  case copyAw8Aw8 =>
    have hsimple : Core.opSimpleConstraints .copyAw8Aw8 =
        (true, [.app [] 13, .app [] 5, .app [] 5, .app [] 13, .app [] 5],
          .app [] 9) := rfl
    rw [simpleSuccess5 l .copyAw8Aw8 ts st v st' (.app [] 13) (.app [] 5)
      (.app [] 5) (.app [] 13) (.app [] 5) (.app [] 9) hsimple]
    simp
  case implode =>
    have hsimple : Core.opSimpleConstraints .implode =
        (true, [.app [.app [] 2] 6], .app [] 8) := rfl
    rw [simpleSuccess1 l .implode ts st v st' (.app [.app [] 2] 6)
      (.app [] 8) hsimple]
    simp
  case explode =>
    have hsimple : Core.opSimpleConstraints .explode =
        (true, [.app [] 8], .app [.app [] 2] 6) := rfl
    rw [simpleSuccess1 l .explode ts st v st' (.app [] 8) (.app [.app [] 2] 6)
      hsimple]
    simp
  case strsub =>
    have hsimple : Core.opSimpleConstraints .strsub =
        (true, [.app [] 8, .app [] 5], .app [] 2) := rfl
    rw [simpleSuccess2 l .strsub ts st v st' (.app [] 8) (.app [] 5)
      (.app [] 2) hsimple]
    simp
  case strlen =>
    have hsimple : Core.opSimpleConstraints .strlen =
        (true, [.app [] 8], .app [] 5) := rfl
    rw [simpleSuccess1 l .strlen ts st v st' (.app [] 8) (.app [] 5) hsimple]
    simp
  case strcat =>
    have hsimple : Core.opSimpleConstraints .strcat =
        (true, [.app [.app [] 8] 6], .app [] 8) := rfl
    rw [simpleSuccess1 l .strcat ts st v st' (.app [.app [] 8] 6)
      (.app [] 8) hsimple]
    simp
    constructor
    · rintro ⟨t1, ht, s1, huni, hst, hv⟩
      refine ⟨t1, ht, s1, ?_, hst, hv⟩
      simpa [hv] using huni
    · rintro ⟨t1, ht, s1, huni, hst, hv⟩
      refine ⟨t1, ht, s1, ?_, hst, hv⟩
      simpa [hv] using huni
  case configGC =>
    have hsimple : Core.opSimpleConstraints .configGC =
        (true, [.app [] 5, .app [] 5], .app [] 9) := rfl
    rw [simpleSuccess2 l .configGC ts st v st' (.app [] 5) (.app [] 5)
      (.app [] 9) hsimple]
    simp
  case ffi m =>
    have hsimple : Core.opSimpleConstraints (.ffi m) =
        (true, [.app [] 8, .app [] 13], .app [] 9) := rfl
    rw [simpleSuccess2 l (.ffi m) ts st v st' (.app [] 8) (.app [] 13)
      (.app [] 9) hsimple]
    simp
  case opassign =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [constrainStep l t1 (.app [t2] 7) (.app [] 9) st v st']
        | cons t3 ts3 =>
          close_op_fail
  case opref =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil =>
        simp [constrainOpModel, Core.opSimpleConstraints, retSuccess]
      | cons t2 ts2 =>
        close_op_fail
  case aalloc =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [constrainStep l t1 (.app [] 5) (.app [t2] 0) st v st']
        | cons t3 ts3 =>
          close_op_fail
  case opapp =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [freshConstrainStepId l t1 (fun r => .app [t2, r] 4) st v st']
          simp
        | cons t3 ts3 =>
          close_op_fail
  case opderef =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil =>
        simp [constrainOpModel, Core.opSimpleConstraints]
        rw [freshConstrainStepId l t1 (fun r => .app [r] 7) st v st']
        simp
      | cons t2 ts2 =>
        close_op_fail
  case vfromList =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil =>
        simp [constrainOpModel, Core.opSimpleConstraints]
        rw [freshConstrainStep l t1 (fun r => .app [r] 6)
          (fun r => .app [r] 10) st v st']
        simp
      | cons t2 ts2 =>
        close_op_fail
  case vlength =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil =>
        simp [constrainOpModel, Core.opSimpleConstraints]
        rw [freshConstrainStep l t1 (fun r => .app [r] 10)
          (fun _ => .app [] 5) st v st']
        simp
      | cons t2 ts2 =>
        close_op_fail
  case aallocEmpty =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil =>
        simp [constrainOpModel, Core.opSimpleConstraints]
        rw [freshConstrainStep l t1 (fun _ => .app [] 9)
          (fun r => .app [r] 0) st v st']
        simp
      | cons t2 ts2 =>
        close_op_fail
  case alength =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil =>
        simp [constrainOpModel, Core.opSimpleConstraints]
        rw [freshConstrainStep l t1 (fun r => .app [r] 0)
          (fun _ => .app [] 5) st v st']
        simp
      | cons t2 ts2 =>
        close_op_fail
  case vsub =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [freshConstrainStep2Id l t1 (fun r => .app [r] 10) t2
            (fun _ => .app [] 5) st v st']
          simp
        | cons t3 ts3 =>
          close_op_fail
  case asub =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [freshConstrainStep2Id l t1 (fun r => .app [r] 0) t2
            (fun _ => .app [] 5) st v st']
          constructor
          · rintro ⟨st'', s1, s2, hf, h1, h2, hst⟩
            exact ⟨st'', hf, s1, h1, s2, h2, hst⟩
          · rintro ⟨st'', hf, s1, h1, s2, h2, hst⟩
            refine ⟨st'', ?_⟩
            refine ⟨s1, ?_⟩
            refine ⟨s2, ?_⟩
            exact ⟨hf, h1, h2, hst⟩
        | cons t3 ts3 =>
          close_op_fail
  case aupdate =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          close_op_fail
        | cons t3 ts3 =>
          cases ts3 with
          | nil =>
            simp [constrainOpModel, Core.opSimpleConstraints]
            rw [constrainStep2 l t1 (.app [t3] 0) t2 (.app [] 5) (.app [] 9)
              st v st']
            constructor
            · rintro ⟨s1, s2, h1, h2, hst, hv⟩
              exact ⟨s1, h1, s2, h2, hst, hv⟩
            · rintro ⟨s1, h1, s2, h2, hst, hv⟩
              exact ⟨s1, s2, h1, h2, hst, hv⟩
          | cons t4 ts4 =>
            close_op_fail
  case arith a p =>
    cases h : TypeSystemHOL.supportedArith a p with
    | none =>
      simp [constrainOpModel, Core.opSimpleConstraints, h, failwith]
    | some arity =>
      simp [constrainOpModel, Core.opSimpleConstraints, h, failwith]
      rw [← ignoreBindRet]
      by_cases hlen : ts.length = arity
      · simp [hlen]
      · simp [hlen, failwith]
  case listAppend =>
    cases ts with
    | nil => close_op_fail
    | cons t1 ts1 =>
      cases ts1 with
      | nil => close_op_fail
      | cons t2 ts2 =>
        cases ts2 with
        | nil =>
          simp [constrainOpModel, Core.opSimpleConstraints]
          rw [freshConstrainStep2 l t1 (fun r => .app [r] 6) t2
            (fun r => .app [r] 6) (fun r => .app [r] 6) st v st']
          constructor
          · rintro ⟨uvar, st'', s1, s2, hf, h1, h2, hst, hv⟩
            refine ⟨uvar, st'', hf, s1, ?_, s2, ?_, hst, hv⟩
            · simpa [hv] using h1
            · simpa [hv] using h2
          · rintro ⟨uvar, st'', hf, s1, h1, s2, h2, hst, hv⟩
            refine ⟨uvar, st'', s1, s2, hf, ?_, ?_, hst, hv⟩
            · simpa [hv] using h1
            · simpa [hv] using h2
        | cons t3 ts3 =>
          close_op_fail
  all_goals close_op_fail

/-- Original local `constrain_op_op_case` (`inferPropsScript.sml:531`): the
operator case splits into the application branch with a unit binding and the
default branch, both reducing to the same constraint call. Length note: HOL is
7 lines from the Theorem line through QED, Lean is 10 lines (about 1.4x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_op_case"]
theorem constrainOpOpCase (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) :
    constrainOpModel l op ts st =
      (match op with
        | .opapp =>
          let _x : Unit := ()
          constrainOpModel l op ts st
        | _ => constrainOpModel l op ts st) := by
  cases op
  all_goals rfl

/-- Original `constrain_op_wfs`: a successful primitive-operator constraint
preserves well-formedness of the substitution. HOL's unused `tvs` binder is
omitted as vacuous for the statement. The constraint model is equal to HOL's
definition for well-formed substitutions only. Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. The theorem carries the
tWfs premise. Length note: HOL is 21 lines from the Theorem line through QED
(1842-1862), Lean is 17 lines using the shared Keeps walk (about 0.8x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_wfs"
  (fmap_as_finite_support_relation := [InferState.subst])]
theorem constrainOpWfs (l : LocErrInfo) (op : Op) (ts : List InferT)
    (t : InferT) (st st' : InferState)
    (h : constrainOpModel l op ts st = (.success t, st') ∧ tWfs st.subst) :
    tWfs st'.subst := by
  rcases h with ⟨hrun, hw⟩
  let R : InferState → InferState → Prop := fun s s' => tWfs s.subst → tWfs s'.subst
  have step : Flapjack.Compiler.Inference.InferProps.InferStep R := {
    refl := fun s h => h
    trans := fun _ _ _ h1 h2 h => h2 (h1 h)
    fresh := by
      intro s h
      simpa using h
    unify := by
      intro s t1 t2 m hm h
      exact tUnifyWfs s.subst t1 t2 m ⟨h, hm⟩ }
  exact (Flapjack.Compiler.Inference.InferProps.keepsConstrainOpModel
    step l op ts st t st' hrun) hw

end Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
