module

public import Flapjack.Pancake.Semantics.PanSem.ClockTimeout
public import Flapjack.Misc.LprefixLub

@[expose] public section

/-! Exact counterpart of panPropsScript.sml:881 evaluate_add_clock_io_events_mono. -/

namespace Flapjack

open PanSemStateFiniteExact

namespace PanPropsAddClockEventsSupport

/-- Canonical finite-support roundtrip for the four state map fields. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

end PanPropsAddClockEventsSupport

/-- Exact HOL clock-increase event monotonicity. The program, state and extra
    clock are universally quantified in HOL order, with no premises. Both
    runs use the finite evaluator whose 21 constructor equations were reviewed
    against the rebound `panSem$evaluate_def` at line 780. The finite-to-broad
    proof supplies domain deciders internally and proves the assembly markers
    total; neither becomes an assumption or a branch in this statement. -/
@[hol "cakeml/pancake/semantics/panPropsScript.sml" "evaluate_add_clock_io_events_mono"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem panPropsEvaluateAddClockIoEventsMono {width : Nat} {σ : Type} [NeZero width] :
    ∀ (exps : Pancake.PanLang.ProgHOL width) (s : PanSemStateFiniteExact width σ) (extra : Nat),
      (evaluateHOLFiniteState s exps).2.ffi.ioEvents <+:
        (evaluateHOLFiniteState { s with clock := s.clock + extra } exps).2.ffi.ioEvents := by
  intro exps s extra
  exact evaluateHOLFiniteState_add_clock_ioEvents_prefix s exps extra

/-- Exact HOL `evaluate_io_events_lprefix_chain`
    (`panPropsScript.sml:1784-1814`): the clock-indexed `fromList` of the
    `io_events` produced by evaluating a program over the finite-support state
    carrier forms an `lprefix_chain`. The event family is the HOL `IMAGE ... UNIV`
    predicate `fun l => ∃ k, l = fromList ...`. -/
@[hol "cakeml/pancake/semantics/panPropsScript.sml" "evaluate_io_events_lprefix_chain"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem panPropsEvaluateIoEventsLprefixChain {width : Nat} {σ : Type} [NeZero width]
    (p : Pancake.PanLang.ProgHOL width) (s : PanSemStateFiniteExact width σ) :
    HolLList.lprefixChain (fun l : HolLList HolIoEvent => ∃ k : Nat,
      HolLList.fromList
        (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents = l) := by
  apply HolLList.lprefixChain_intro
  intro l1 l2 hl hr
  rcases hl with ⟨k1, hk1⟩
  rcases hr with ⟨k2, hk2⟩
  rw [← hk1, ← hk2]
  rcases Nat.le_total k1 k2 with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hpre := panPropsEvaluateAddClockIoEventsMono p { s with clock := k1 } d
    have hstate :
        ({ { s with clock := k1 } with clock := k1 + d } :
          PanSemStateFiniteExact width σ) = { s with clock := k1 + d } := rfl
    rw [hstate] at hpre
    exact Or.inl ((HolLList.lprefix_fromList _ _).2 hpre)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hpre := panPropsEvaluateAddClockIoEventsMono p { s with clock := k2 } d
    have hstate :
        ({ { s with clock := k2 } with clock := k2 + d } :
          PanSemStateFiniteExact width σ) = { s with clock := k2 + d } := rfl
    rw [hstate] at hpre
    exact Or.inr ((HolLList.lprefix_fromList _ _).2 hpre)

end Flapjack
