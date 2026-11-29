module

public import Flapjack.Pancake.Semantics.PanItree.Ltree
public import Flapjack.Misc.LList

@[expose] public section

/-!
# `pan_itreeSem`: `trace_prefix` and `trace_prefix0`

HOL `pan_itreeSemScript.sml:1639-1712` defines the FFI trace of an interaction
tree: `LFLATTEN (LUNFOLD step (SND fs, th))` where `step` walks `Ret`/`Tau`/`Vis`.
A `Ret` ends the trace, a `Tau` steps without emitting, and a `Vis` asks the
oracle: a length-preserving `Oracle_return` emits one `IO_event` with the zipped
bytes and continues with the new host state, a length-changing one continues
with `FFI_failed` and no event, and `Oracle_final` continues with the outcome.

`trace_prefix0` is the same with the internal answers of `trace_prefix` collapsed
(`INL (INL x)`/`INL (INR ws)` become `INL x`/`INR ws`).

The source uses HOL's `LUNFOLD`/`LFLATTEN`, rendered here by `lunfold` and
`lflatten` from `Flapjack/Misc/LList.lean`; `LNIL` is `lnil` and `IO_event s c
(ZIP (ws, ws'))` is the `HolIoEvent` record with the zipped byte list.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.HolLList

/-- The itree payload `α ptree` spelled out so that the width-indexed carrier is
    visible in the tagged signatures. -/
abbrev PanItreeTree (width : Nat) [NeZero width] :=
  HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width))
    (HolFfiName × List (BitVec 8) × List (BitVec 8))
    ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width))

/-- HOL `trace_prefix_def` (`pan_itreeSemScript.sml:1639-1653`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix_def" 1639
  (words_as_type_indexed_bitvec)]
noncomputable def holTracePrefix {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (th : HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    HolLList HolIoEvent :=
  HolLList.lflatten (lunfold
    (fun step : σ × PanItreeTree width =>
      match holFirstStep step.2 with
      | .ret _ => none
      | .tau u => some ((step.1, u), lnil)
      | .vis (s, conf, ws) k =>
          match fs.1 s step.1 conf ws with
          | .ret fs' ws' =>
              if ws.length ≠ ws'.length then
                some ((step.1, k (.inl (.inl HolFfiOutcome.failed))), lnil)
              else
                some ((fs', k (.inl (.inr ws'))),
                  lcons { name := s, configuration := conf, bytes := ws.zip ws' } lnil)
          | .final outcome =>
              some ((step.1, k (.inl (.inl outcome))), lnil))
    (fs.2, th))

/-- HOL `trace_prefix0_def` (`pan_itreeSemScript.sml:1674-1689`): the trace
    over an itree whose answer type is the FFI half, with the internal answers
    collapsed (`INL (INL x)`/`INL (INR ws)` become `INL x`/`INR ws`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix0_def" 1674]
noncomputable def holTracePrefix0 {σ β : Type}
    (fs : HolFst σ)
    (th : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) β) : HolLList HolIoEvent :=
  HolLList.lflatten (lunfold
    (fun step : σ × HolItree (HolFfiOutcome ⊕ List (BitVec 8))
        (HolFfiName × List (BitVec 8) × List (BitVec 8)) β =>
      match holFirstStep step.2 with
      | .ret _ => none
      | .tau u => some ((step.1, u), lnil)
      | .vis (s, conf, ws) k =>
          match fs.1 s step.1 conf ws with
          | .ret fs' ws' =>
              if ws.length ≠ ws'.length then
                some ((step.1, k (.inl HolFfiOutcome.failed)), lnil)
              else
                some ((fs', k (.inr ws')),
                  lcons { name := s, configuration := conf, bytes := ws.zip ws' } lnil)
          | .final outcome =>
              some ((step.1, k (.inl outcome)), lnil))
    (fs.2, th))

/-- HOL `trace_prefix_simps` (`pan_itreeSemScript.sml:1655-1672`): a `Ret` ends
    the trace, a `Tau` steps, and a `Vis` asks the oracle. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix_simps" 1657
  (words_as_type_indexed_bitvec)]
theorem holTracePrefixSimps {σ : Type} {width : Nat} [NeZero width] (fs : HolFst σ) :
    (∀ r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width),
      holTracePrefix fs (ret r) = lnil) ∧
    (∀ u : PanItreeTree width,
      holTracePrefix fs (tau u) = holTracePrefix fs u) ∧
    (∀ (s : HolFfiName) (c ws : List (BitVec 8))
        (k : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
          PanItreeTree width),
      holTracePrefix fs (vis (s, c, ws) k) =
        match fs.1 s fs.2 c ws with
        | .ret fs' ws' =>
            if ws.length ≠ ws'.length then
              holTracePrefix fs (k (.inl (.inl HolFfiOutcome.failed)))
            else
              lcons { name := s, configuration := c, bytes := ws.zip ws' }
                (holTracePrefix (fs.1, fs') (k (.inl (.inr ws'))))
        | .final outcome => holTracePrefix fs (k (.inl (.inl outcome)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    simp only [holTracePrefix]
    rw [lunfoldHOL]
    simp only [holFirstStep_ret, lflattenHOL_THM]
  · intro u
    simp only [holTracePrefix]
    rw [lunfoldHOL]
    simp only [holFirstStep_tau, lflattenHOL_THM]
  · intro s c ws k
    simp only [holTracePrefix]
    rw [lunfoldHOL]
    simp only [holFirstStep_vis]
    cases ho : fs.1 s fs.2 c ws with
    | ret fs' ws' =>
        dsimp only
        split_ifs with hlen
        · simp only [lflattenHOL_THM]
        · simp only [lflattenHOL_THM]
    | final outcome =>
        dsimp only
        simp only [lflattenHOL_THM]

/-- HOL `trace_prefix0_simps` (`pan_itreeSemScript.sml:1692-1709`): the same
    three cases over the collapsed-answer tree. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix0_simps" 1692]
theorem holTracePrefix0Simps {σ : Type} (fs : HolFst σ) :
    (∀ {β : Type} (r : β),
      holTracePrefix0 (β := β) fs (ret r) = lnil) ∧
    (∀ {γ : Type}
        (u : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
          (HolFfiName × List (BitVec 8) × List (BitVec 8)) γ),
      holTracePrefix0 fs (tau u) = holTracePrefix0 fs u) ∧
    (∀ {δ : Type} (s : HolFfiName) (c ws : List (BitVec 8))
        (k : HolFfiOutcome ⊕ List (BitVec 8) →
          HolItree (HolFfiOutcome ⊕ List (BitVec 8))
            (HolFfiName × List (BitVec 8) × List (BitVec 8)) δ),
      holTracePrefix0 fs (vis (s, c, ws) k) =
        match fs.1 s fs.2 c ws with
        | .ret fs' ws' =>
            if ws.length ≠ ws'.length then
              holTracePrefix0 fs (k (.inl HolFfiOutcome.failed))
            else
              lcons { name := s, configuration := c, bytes := ws.zip ws' }
                (holTracePrefix0 (fs.1, fs') (k (.inr ws')))
        | .final outcome => holTracePrefix0 fs (k (.inl outcome))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β r
    simp only [holTracePrefix0]
    rw [lunfoldHOL]
    simp only [holFirstStep_ret, lflattenHOL_THM]
  · intro γ u
    simp only [holTracePrefix0]
    rw [lunfoldHOL]
    simp only [holFirstStep_tau, lflattenHOL_THM]
  · intro δ s c ws k
    simp only [holTracePrefix0]
    rw [lunfoldHOL]
    simp only [holFirstStep_vis]
    cases ho : fs.1 s fs.2 c ws with
    | ret fs' ws' =>
        dsimp only
        split_ifs with hlen
        · simp only [lflattenHOL_THM]
        · simp only [lflattenHOL_THM]
    | final outcome =>
        dsimp only
        simp only [lflattenHOL_THM]

end Flapjack
