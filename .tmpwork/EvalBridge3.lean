module

public import Flapjack.Pancake.Semantics.PanItree.Theorems

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang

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

theorem holEvalExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) [h : DecidablePred s.memaddrs]
    (t : Nat) (ffi : HolFfiState σ) (e : ExpHOL width) :
    @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width›
        (extHOL s t ffi) h e = evalBStateHOLFinite s e := by
  simp only [PanSemStateFiniteExact.evalHOLFinite, evalBStateHOLFinite]
  rw [evalHOLExact_eq_evalBStateExact (state := (extHOL s t ffi).toExact) (h := h)]
  rfl

theorem holEvalBst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) [h : DecidablePred s.memaddrs]
    (e : ExpHOL width) :
    @evalBStateHOLFinite width ‹NeZero width› (bstHOL s) h e =
      PanSemStateFiniteExact.evalHOLFinite s e := by
  simp only [PanSemStateFiniteExact.evalHOLFinite, evalBStateHOLFinite]
  rw [evalHOLExact_eq_evalBStateExact (state := s.toExact) (h := h)]
  rfl

theorem holOptMmapEvalExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) [h : DecidablePred s.memaddrs]
    (t : Nat) (ffi : HolFfiState σ) (es : List (ExpHOL width)) :
    es.mapM (fun e => @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width›
        (extHOL s t ffi) h e) = es.mapM (evalBStateHOLFinite s) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons, holEvalExt]

theorem holOptMmapEvalBst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) [h : DecidablePred s.memaddrs]
    (es : List (ExpHOL width)) :
    es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s) h e) =
      es.mapM (PanSemStateFiniteExact.evalHOLFinite s) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons, holEvalBst]

theorem holEvalEq {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (s' : PanSemStateFiniteExact width σ)
    [h : DecidablePred s.memaddrs] [h' : DecidablePred s'.memaddrs]
    (e : ExpHOL width) :
    (s = bstHOL s' → evalBStateHOLFinite s e = PanSemStateFiniteExact.evalHOLFinite s' e) ∧
      ∀ (t : Nat) (f : HolFfiState σ),
        s' = extHOL s t f → evalBStateHOLFinite s e = PanSemStateFiniteExact.evalHOLFinite s' e := by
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

#print axioms holOptMmapEvalExt
#print axioms holOptMmapEvalBst
#print axioms holEvalEq

end Flapjack
