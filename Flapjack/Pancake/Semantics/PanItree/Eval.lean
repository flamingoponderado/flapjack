module

public import Flapjack.Pancake.Semantics.PanItree.Handlers

@[expose] public section

/-!
# The `pan_itreeSem` ↔ `panSem` `eval` bridge

HOL `pan_itreeSemScript.sml:661-800` proves that the `bstate` evaluator
`eval` agrees with `panSem$eval` on the states related by `ext` and `bst`.
In HOL both evaluators are the one overloaded name `eval`, so each theorem is
a single `recInduct` plus `simp [eval_def, panSemTheory.eval_def]`.  In Lean
the two evaluators are separate definitions over separate carriers —
`evalBStateHOLExact` over the broad `PanBStateExact` (`BState.lean`) and
`evalHOLExact` over the broad `PanSemStateExact` (`PanSem/EvalExact.lean`) —
with the same fifteen clauses.  The port therefore proves the clause-level
bridge `evalHOLExact_eq_evalBStateExact` first (a joint induction over the
expression, the two list helpers, and the `bstate` projection
`PanSemStateExact.toBState`), and then reads each HOL theorem off it.

The tagged theorems carry the `fmap_as_finite_support_relation` qualifier
because their statements relate the four translated `|->` fields of
`PanBStateFiniteExact` and `PanSemStateFiniteExact` (the carriers are named in
the statements so the checker can resolve both owners), and
`words_as_type_indexed_bitvec` for HOL's type-indexed `'a word` and
`'ffi ffi_state`.  The decidability of `memaddrs` is an instance binder
because Lean's evaluators take it explicitly (HOL's `eval` is classical); it
is discharged by `Classical.propDecidable` and adds no mathematical premise,
matching the convention recorded in `Theorems.lean`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang

/-- Project a `panSem` state to its `bstate` counterpart, dropping `clock` and
    `ffi` (the two components HOL's `bstate` does not have). -/
def PanSemStateExact.toBState {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateExact width σ) : PanBStateExact width where
  locals := state.locals
  globals := state.globals
  structs := state.structs
  code := state.code
  eshapes := state.eshapes
  memory := state.memory
  memaddrs := state.memaddrs
  shMemaddrs := state.shMemaddrs
  be := state.be
  baseAddr := state.baseAddr
  topAddr := state.topAddr

/-- The clause-level bridge between the two exact evaluators: over the
    `bstate` projection of a `panSem` state the `panSem` evaluator and the
    `pan_itreeSem` evaluator agree.  Untagged (a Lean-side helper for the
    tagged `eval_ext`/`eval_bst` theorems): it is proved by the joint
    induction of the two identical fifteen-clause definitions. -/
theorem evalHOLExact_eq_evalBStateExact {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateExact width σ) [h : DecidablePred state.memaddrs]
    (e : ExpHOL width) :
    evalHOLExact state e =
      @evalBStateHOLExact width ‹NeZero width› state.toBState h e := by
  induction e using evalHOLExact.induct (state := state)
    (motive_2 := fun fs =>
      evalListFieldsHOLExact state fs =
        @evalListFieldsBStateHOLExact width ‹NeZero width› state.toBState h fs)
    (motive_3 := fun es =>
      evalListHOLExact state es =
        @evalListBStateHOLExact width ‹NeZero width› state.toBState h es)
  all_goals
    simp_all only [PanSemStateExact.toBState, evalHOLExact, evalBStateHOLExact,
      evalListHOLExact, evalListBStateHOLExact, evalListFieldsHOLExact,
      evalListFieldsBStateHOLExact]
  all_goals rfl

/-! Canonical finite-map witnesses for this module's
`fmap_as_finite_support_relation` qualifiers: the two carriers'
`HolFiniteMapExact` fields are invertibly related to their broad counterparts
(re-exported from the owning modules through `PanItreeHandlerWitness`). -/

/-- The `PanSemStateFiniteExact` roundtrip. -/
private theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
      (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanItreeHandlerWitness.holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact

/-- The `PanBStateFiniteExact` roundtrip. -/
private theorem holFmapAsFiniteSupportRelationWitness_PanBStateFiniteExact
    {width : Nat} [NeZero width] :
    (∀ (state : PanBStateExact width) (h : state.FiniteSupport),
        (PanBStateFiniteExact.ofExact state h).toExact = state) ∧
      (∀ state : PanBStateFiniteExact width,
        PanBStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanItreeHandlerWitness.holFmapAsFiniteSupportRelationWitness_PanBStateFiniteExact

/-- HOL `eval_ext` (`pan_itreeSemScript.sml:661`): evaluating an expression in
    the `panSem` state built by `ext` from a `bstate` gives the `bstate`
    evaluation. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_ext" 661
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holEvalExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) [h : DecidablePred s.memaddrs]
    (t : Nat) (ffi : HolFfiState σ) (e : ExpHOL width) :
    @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width›
        (extHOL s t ffi : PanSemStateFiniteExact width σ) h e =
      evalBStateHOLFinite s e := by
  simp only [PanSemStateFiniteExact.evalHOLFinite, evalBStateHOLFinite]
  rw [evalHOLExact_eq_evalBStateExact (state := (extHOL s t ffi).toExact) (h := h)]
  rfl

/-- HOL `opt_mmap_eval_ext` (`pan_itreeSemScript.sml:672`): the `OPT_MMAP`
    list step of `eval` agrees on `ext`-built states. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "opt_mmap_eval_ext" 672
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holOptMmapEvalExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) [h : DecidablePred s.memaddrs]
    (t : Nat) (ffi : HolFfiState σ) (es : List (ExpHOL width)) :
    es.mapM (fun e => @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width›
        (extHOL s t ffi : PanSemStateFiniteExact width σ) h e) =
      es.mapM (evalBStateHOLFinite s) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons]
      rw [holEvalExt, ih]

/-- HOL `eval_bst` (`pan_itreeSemScript.sml:736`): evaluating an expression in
    the `bstate` built by `bst` from a `panSem` state gives the `panSem`
    evaluation. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_bst" 736
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holEvalBst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) [h : DecidablePred s.memaddrs]
    (e : ExpHOL width) :
    @evalBStateHOLFinite width ‹NeZero width›
        (bstHOL s : PanBStateFiniteExact width) h e =
      PanSemStateFiniteExact.evalHOLFinite s e := by
  simp only [PanSemStateFiniteExact.evalHOLFinite, evalBStateHOLFinite]
  rw [evalHOLExact_eq_evalBStateExact (state := s.toExact) (h := h)]
  rfl

/-- HOL `opt_mmap_eval_bst` (`pan_itreeSemScript.sml:747`): the `OPT_MMAP`
    list step of `eval` agrees on `bst`-built states. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "opt_mmap_eval_bst" 747
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holOptMmapEvalBst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) [h : DecidablePred s.memaddrs]
    (es : List (ExpHOL width)) :
    es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width›
        (bstHOL s : PanBStateFiniteExact width) h e) =
      es.mapM (PanSemStateFiniteExact.evalHOLFinite s) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons]
      rw [holEvalBst, ih]

/-- HOL `eval_eq` (`pan_itreeSemScript.sml:782`): the `bstate` and `panSem`
    evaluators agree whenever the two states are related by `bst` or by
    `ext`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_eq" 782
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holEvalEq {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (s' : PanSemStateFiniteExact width σ)
    [h : DecidablePred s.memaddrs] [h' : DecidablePred s'.memaddrs]
    (e : ExpHOL width) :
    (s = bstHOL s' → evalBStateHOLFinite s e = PanSemStateFiniteExact.evalHOLFinite s' e) ∧
      ∀ (t : Nat) (f : HolFfiState σ),
        s' = extHOL s t f →
          evalBStateHOLFinite s e = PanSemStateFiniteExact.evalHOLFinite s' e := by
  constructor
  · intro hb
    subst hb
    have hh : h = h' := Subsingleton.elim h h'
    rw [hh]
    exact holEvalBst s' e
  · intro t f he
    subst he
    have hh : h' = h := Subsingleton.elim h' h
    rw [hh]
    exact (holEvalExt s t f e).symm

end Flapjack
