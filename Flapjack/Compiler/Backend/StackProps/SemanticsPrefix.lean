module

public import Flapjack.Compiler.Backend.StackProps.EvaluateIoEventsMono
public import Flapjack.Compiler.Backend.StackProps.EvaluateAddClockIoEventsMono
public import Flapjack.Compiler.Backend.Semantics.StackSem.Semantics
public import Flapjack.Misc.LprefixLub

@[expose] public section

/-! Prefix facts for the StackSem observational semantics, from
`stackPropsScript.sml` (`semantics_Terminate_IMP_PREFIX`). -/
namespace Flapjack.Compiler.Backend.StackProps.SemanticsPrefix
open Flapjack Compiler.Backend.StackLang Compiler.Backend.StackProps.EvaluateIoEventsMono
open Compiler.Backend.StackProps.EvaluateAddClockIoEventsMono

namespace StackSemPrefixSupport

/-- Canonical codec for the actual imported native evaluator state. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C F : Type} :
    (∀ (state : StackSemStateBroad width C F) (h : state.FiniteSupport),
      (StackSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : StackSemStateFiniteExact width C F,
      StackSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  StackSemStateSupport.holFmapAsFiniteSupportWitness

end StackSemPrefixSupport

/-- Original `semantics_Terminate_IMP_PREFIX` (`stackPropsScript.sml:709`): a
    terminating run reports a trace that extends the starting FFI events. -/
@[hol "cakeml/compiler/backend/semantics/stackPropsScript.sml" "semantics_Terminate_IMP_PREFIX"
  (fmap_as_finite_support := [regs, fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem semanticsTerminateImpPrefix {width : Nat} [NeZero width] {C F : Type}
    (start : Nat) (s : StackSemStateFiniteExact width C F) (outcome : HolOutcome)
    (l : List HolIoEvent)
    (h : StackSemEvaluate.semantics start s = .terminate outcome l) :
    s.ffi.ioEvents <+: l := by
  rw [StackSemEvaluate.semantics_eq_aux] at h
  unfold StackSemEvaluate.semanticsAux at h
  split at h
  · cases h
  · split at h
    · rename_i res hopt
      obtain ⟨k, t, r, outcome', hev, _, hterm⟩ := holOptionSome_some hopt
      have hpre := evaluateIoEventsMono (.call none (.inl start) none)
        { s with clock := k } _ t hev
      rw [h] at hterm
      injection hterm with _ hl
      simpa [hl] using hpre
    · cases h

/-- A zero-clock entry call cannot extend the starting FFI events; this is the
    `CASE_TAC` in the HOL proof of `semantics_Diverge_IMP_LPREFIX` (Flapjack
    infrastructure, no separate HOL declaration). -/
theorem evaluateCallZeroEvents {width : Nat} [NeZero width] {C F : Type}
    (start : Nat) (s : StackSemStateFiniteExact width C F) :
    (StackSemEvaluate.evaluate ((.call none (.inl start) none : HolProg width),
      { s with clock := 0 })).2.ffi.ioEvents = s.ffi.ioEvents := by
  rw [StackSemEvaluate.evaluate_call]
  split
  · split
    · rfl
    · split
      · rfl
      · rw [ite_eq_left (by simp)]
        simp [StackSemStateOps.emptyEnv]
  · split
    · rfl
    · rw [ite_eq_left (by simp)]
      simp [StackSemStateOps.emptyEnv]

/-- Flapjack infrastructure for `semantics_Diverge_IMP_LPREFIX`: the divergent
    branch of `semanticsAux` is exactly the least upper bound of the
    clock-indexed trace chain. No separate HOL declaration. -/
private theorem semanticsAuxDivergeEq {width : Nat} [NeZero width] {C F : Type}
    (E : Nat → Option (StackSemResult width) × StackSemStateFiniteExact width C F)
    (l : HolLList HolIoEvent) (h : StackSemEvaluate.semanticsAux E = .diverge l) :
    l = HolLList.buildLprefixLub
      (fun ll => ∃ k, ll = HolLList.fromList (E k).2.ffi.ioEvents) := by
  classical
  unfold StackSemEvaluate.semanticsAux at h
  split_ifs at h with hfail
  split at h
  · rename_i res hsome
    rw [h] at hsome
    obtain ⟨k, t, r, outcome, _, _, hterm⟩ := holOptionSome_some hsome
    cases hterm
  · injection h with hl
    exact hl.symm

/-- Original `semantics_Diverge_IMP_LPREFIX` (`stackPropsScript.sml:717-740`): a
    diverging run's infinite trace extends the starting FFI events. -/
@[hol "cakeml/compiler/backend/semantics/stackPropsScript.sml" "semantics_Diverge_IMP_LPREFIX"
  (fmap_as_finite_support := [regs, fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem semanticsDivergeImpLprefix {width : Nat} [NeZero width] {C F : Type}
    (start : Nat) (s : StackSemStateFiniteExact width C F) (l : HolLList HolIoEvent)
    (h : StackSemEvaluate.semantics start s = .diverge l) :
    HolLList.lprefix (HolLList.fromList s.ffi.ioEvents) l := by
  rw [StackSemEvaluate.semantics_eq_aux] at h
  have hbound := semanticsAuxDivergeEq _ l h
  rw [hbound]
  refine HolLList.buildLprefixLub_upper ?_ (HolLList.fromList s.ffi.ioEvents) ⟨0, ?_⟩
  · refine HolLList.lprefixChain_intro ?_
    intro ll1 ll2 h1 h2
    obtain ⟨k1, rfl⟩ := h1
    obtain ⟨k2, rfl⟩ := h2
    rcases Nat.le_total k1 k2 with hle | hle
    · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact Or.inl ((HolLList.lprefix_fromList _ _).mpr
        (evaluateAddClockIoEventsMono extra _ _))
    · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact Or.inr ((HolLList.lprefix_fromList _ _).mpr
        (evaluateAddClockIoEventsMono extra _ _))
  · rw [evaluateCallZeroEvents]

end Flapjack.Compiler.Backend.StackProps.SemanticsPrefix
