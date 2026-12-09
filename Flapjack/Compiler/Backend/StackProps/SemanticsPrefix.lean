module

public import Flapjack.Compiler.Backend.StackProps.EvaluateIoEventsMono
public import Flapjack.Compiler.Backend.Semantics.StackSem.Semantics

@[expose] public section

/-! Prefix facts for the StackSem observational semantics, from
`stackPropsScript.sml` (`semantics_Terminate_IMP_PREFIX`). -/
namespace Flapjack.Compiler.Backend.StackProps.SemanticsPrefix
open Flapjack Compiler.Backend.StackLang Compiler.Backend.StackProps.EvaluateIoEventsMono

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

end Flapjack.Compiler.Backend.StackProps.SemanticsPrefix
