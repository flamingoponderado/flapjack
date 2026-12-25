module

public import Flapjack.Pancake.Proofs.PanGlobals
public import Flapjack.Pancake.Semantics.PanSem.EvaluateClock
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

namespace Flapjack.PanGlobalsUnchangedLocalCallNoHandler
open Flapjack.Pancake.PanLang
open Flapjack.PanSemStateFiniteExact

/-- Canonical finite-state roundtrip re-export, with no standalone HOL original. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

/-- Genuine non-tail Call-without-handler evaluate_unchanged_local case.
The original good_res/non-Error premise admits only normal non-tail returns.
Caller locals are restored; a local target differs from the nonfree name.
Retains the unused value binder and adds no premise or callee IH. -/
@[hol "cakeml/pancake/proofs/pan_globalsProofScript.sml" "evaluate_unchanged_local"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem evaluateUnchangedLocal_CallNoHandler {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (_value : ValueHOL width) (target : Option (VarKind × MlS))
    (function : MlS) (arguments : List (ExpHOL width)) (state : PanSemStateFiniteExact width σ)
    (result : Option (PanSemResultExact width)) (post : PanSemStateFiniteExact width σ)
    (h : name ∉ freeVarIdsHOL (.call (some (target, none)) function arguments) ∧
      evaluateHOLFiniteState state (.call (some (target, none)) function arguments) = (result, post) ∧
      goodResHOL result = true ∧ result ≠ some .error) :
    post.locals.lookup name = state.locals.lookup name := by
  classical
  obtain ⟨hfresh, heval, hgood, herror⟩ := h
  have hn : ∀ destination, target = some (.local, destination) → name ≠ destination := by
    intro destination ht he
    subst target
    subst name
    simp [freeVarIdsHOL] at hfresh
  rw [evaluateHOLFiniteState_call] at heval
  case_eqs at heval
  case h_2 => rfl
  case h_3.isTrue =>
    rename_i _ _ _ _ kind nm _
    cases kind with
    | «local» =>
        simp only [setKvarHOLFinite, setVarHOLFinite,
          HolFiniteMapExact.update, FUPDATE, beq_iff_eq,
          Ne.symm (hn nm rfl)]
        rfl
    | «global» => rfl
  case h_6 =>
    rename_i other _ hbreak hcont hret hexn _
    cases other with
    | «break» => exact (hbreak rfl).elim
    | «continue» => exact (hcont rfl).elim
    | returned v => exact (hret v rfl).elim
    | exception eid v => exact (hexn eid v rfl).elim
    | error => exact (herror rfl).elim
    | timeOut => simp [goodResHOL] at hgood
    | finalFfi event => simp [goodResHOL] at hgood

end Flapjack.PanGlobalsUnchangedLocalCallNoHandler
