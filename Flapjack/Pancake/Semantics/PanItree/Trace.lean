module

public import Flapjack.Pancake.Semantics.PanItree.Ltree
public import Flapjack.Pancake.Semantics.PanItree.CompFfi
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
theorem holTracePrefixSimps {σ : Type} (fs : HolFst σ) :
    (∀ {wRet : Nat} [NeZero wRet]
        (r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact wRet) × PanBStateFiniteExact wRet)),
      holTracePrefix fs (ret r) = lnil) ∧
    (∀ {wTau : Nat} [NeZero wTau] (u : PanItreeTree wTau),
      holTracePrefix fs (tau u) = holTracePrefix fs u) ∧
    (∀ {wVis : Nat} [NeZero wVis] (s : HolFfiName) (c ws : List (BitVec 8))
        (k : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact wVis) × PanBStateFiniteExact wVis)) →
          PanItreeTree wVis),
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
  · intro _ _ _
    simp only [holTracePrefix]
    rw [lunfoldHOL]
    simp only [holFirstStep_ret, lflattenHOL_THM]
  · intro _ _ _
    simp only [holTracePrefix]
    rw [lunfoldHOL]
    simp only [holFirstStep_tau, lflattenHOL_THM]
  · intro _ _ s c ws k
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

/-- The `Tau` clause of `holTracePrefixSimps`, as a rewrite rule. -/
theorem holTracePrefixTau {σ : Type} {width : Nat} [NeZero width] (fs : HolFst σ)
    (u : PanItreeTree width) :
    holTracePrefix fs (tau u) = holTracePrefix fs u :=
  (holTracePrefixSimps fs).2.1 u

/-- HOL `trace_prefix_FUNPOW_Tau` (`pan_itreePropsScript.sml:423-428`): a `Tau`
    iteration does not change the trace. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_FUNPOW_Tau" 423
  (words_as_type_indexed_bitvec)]
theorem holTracePrefixFunpowTau {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (n : Nat)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holTracePrefix fs ((tau^[n]) t) = holTracePrefix fs t := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', holTracePrefixTau fs, ih]

/-- HOL `trace_prefix0_FUNPOW_Tau` (`pan_itreePropsScript.sml:464-469`): the
    same for the collapsed-answer trace. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix0_FUNPOW_Tau" 464]
theorem holTracePrefix0FunpowTau {σ : Type} {β : Type} (fs : HolFst σ) (n : Nat)
    (t : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) β) :
    holTracePrefix0 fs ((tau^[n]) t) = holTracePrefix0 fs t := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', (holTracePrefix0Simps fs).2.1, ih]

/-- HOL `lnil_def` (`pan_itreePropsScript.sml:376-377`, marked there as a
    candidate move to `llistTheory`): the infinite lazy list of empty byte
    lists. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "lnil_def" 376]
def holTraceLnil {α : Type} : HolLList (HolLList α) :=
  lunfold (fun _ => some ((), (lnil : HolLList α))) ()

/-- Every entry of `holTraceLnil` is the empty lazy list. -/
theorem holTraceLnilStep {α : Type} (n : Nat) :
    lunfoldStep (fun _ => some ((), (lnil : HolLList α))) () n =
      some ((), (lnil : HolLList α)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [lunfoldStep, ih, Option.bind]

theorem holTraceLnilRep {α : Type} (n : Nat) :
    (holTraceLnil (α := α)).rep n = some (lnil : HolLList α) := by
  simp only [holTraceLnil, lunfold, holTraceLnilStep, Option.map_some]

/-- HOL `lnil` (`pan_itreePropsScript.sml:380-383`): consing an empty list onto
    the infinite list of empty lists changes nothing. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "lnil" 380]
theorem holTraceLnilCons {α : Type} :
    lcons (lnil : HolLList α) (holTraceLnil (α := α)) = holTraceLnil := by
  apply ext_of_rep
  intro n
  cases n with
  | zero => simp [lcons, holTraceLnilRep]
  | succ k => simp [lcons, holTraceLnilRep]

/-- The spin's root observation is a `Tau`, since `spin = Tau spin`. -/
theorem holFirstStep_spin {α ε ρ : Type} :
    holFirstStep (holSpin (α := α) (ε := ε) (ρ := ρ)) =
      HolItreeNext.tau (holSpin (α := α) (ε := ε) (ρ := ρ)) := by
  conv_lhs => rw [holSpin_eq]
  exact holFirstStep_tau holSpin

/-- HOL `trace_prefix_spin` (`pan_itreePropsScript.sml:388-401`): a diverging
    tree produces no FFI trace. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_spin" 388
  (words_as_type_indexed_bitvec)]
theorem holTracePrefixSpin {σ : Type} {width : Nat} [NeZero width] (fs : HolFst σ) :
    holTracePrefix fs
        (holSpin : HolItree
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width))
          (HolFfiName × List (BitVec 8) × List (BitVec 8))
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width))) =
      (lnil : HolLList HolIoEvent) := by
  rw [holTracePrefix]
  rw [lflatten_eq_lnil]
  apply every_coind (P := fun x => x = (lnil : HolLList HolIoEvent))
    (Q := fun ll => ll = holTraceLnil (α := HolIoEvent))
  · intro hd t ht
    have h1 : lcons hd t = lcons (lnil : HolLList HolIoEvent) holTraceLnil :=
      ht.trans holTraceLnilCons.symm
    exact ⟨(lcons_inj h1).1, (lcons_inj h1).2⟩
  · rw [holTraceLnil]
    rw [lunfold_bisimulation]
    refine ⟨fun y1 (_ : Unit) =>
      y1.2 = (holSpin : HolItree (PanItreePayload width)
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        (PanItreePayload width)), rfl, ?_⟩
    intro y1 y2 hy
    rw [hy]
    refine Or.inr ⟨lnil, (y1.1, holSpin), (), ?_, ?_, ?_⟩
    · simp only [holFirstStep_spin]
    · rfl
    · rfl

/-- HOL `trace_prefix0_spin` (`pan_itreePropsScript.sml:447-459`): the
    collapsed-answer trace of a diverging tree is empty. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix0_spin" 447]
theorem holTracePrefix0Spin {σ β : Type} (fs : HolFst σ) :
    holTracePrefix0 fs
        (holSpin : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
          (HolFfiName × List (BitVec 8) × List (BitVec 8)) β) =
      (lnil : HolLList HolIoEvent) := by
  rw [holTracePrefix0]
  rw [lflatten_eq_lnil]
  apply every_coind (P := fun x => x = (lnil : HolLList HolIoEvent))
    (Q := fun ll => ll = holTraceLnil (α := HolIoEvent))
  · intro hd t ht
    have h1 : lcons hd t = lcons (lnil : HolLList HolIoEvent) holTraceLnil :=
      ht.trans holTraceLnilCons.symm
    exact ⟨(lcons_inj h1).1, (lcons_inj h1).2⟩
  · rw [holTraceLnil]
    rw [lunfold_bisimulation]
    refine ⟨fun y1 (_ : Unit) =>
      y1.2 = (holSpin : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
        (HolFfiName × List (BitVec 8) × List (BitVec 8)) β), rfl, ?_⟩
    intro y1 y2 hy
    rw [hy]
    refine Or.inr ⟨lnil, (y1.1, holSpin), (), ?_, ?_, ?_⟩
    · simp only [holFirstStep_spin]
    · rfl
    · rfl

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- HOL `trace_eq_lemma` (`pan_itreePropsScript.sml:484-512`): collapsing the
    internal answers of the `itree_unfold` used by `itree_evaluate` gives the
    same trace as `trace_prefix` on the original `ptree`.  HOL writes the
    relabelling as `case x of Ret r => Ret' … | Tau t => Tau' t |
    Vis e f => Vis' e (λx. f (INL x))`; over the reviewed carrier the case
    split is `holFirstStep`.

    The `linter.unusedSimpArgs` option is scoped to this proof: the `simp`
    calls need their lemmas to beta-reduce the `lunfold` generators (removing
    any of them makes the goal fail), but the linter inspects the goal before
    that reduction and reports them as unused. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_eq_lemma" 484
  (words_as_type_indexed_bitvec)]
theorem holTraceEqLemma {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (a : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (t : HolPtree width) :
    holTracePrefix0 fs (holUnfold (fun x : HolPtree width =>
      match holFirstStep x with
      | .ret r => .ret (match r with
          | .inl _ => a
          | .inr p => p)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y))) t) =
      holTracePrefix fs t := by
  classical
  set f : HolPtree width → HolItreeNext (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) (HolPtree width) :=
    (fun x => match holFirstStep x with
      | .ret r => .ret (match r with
          | .inl _ => a
          | .inr p => p)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y))) with hf
  rw [holTracePrefix, holTracePrefix0]
  apply congrArg HolLList.lflatten
  rw [lunfold_bisimulation]
  refine ⟨fun y1 y2 => y1.1 = y2.1 ∧ ∃ s : HolPtree width,
      y1.2 = holUnfold f s ∧ y2.2 = s, ⟨rfl, t, rfl, rfl⟩, ?_⟩
  rintro ⟨fs1, u1⟩ ⟨fs2, u2⟩ ⟨hfs, s, hu1, hu2⟩
  rw [hfs, hu1, hu2]
  have hfstep : f s = match holFirstStep s with
      | .ret r => .ret (match r with
          | .inl _ => a
          | .inr p => p)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y)) := by rw [hf]
  rw [holUnfold_eq, hfstep]
  cases hs : holFirstStep s with
  | ret r =>
      left
      refine ⟨?_, ?_⟩
      · simp [holFirstStep_ret]
      · simp [hs]
  | tau u =>
      right
      refine ⟨lnil, (fs2, holUnfold f u), (fs2, u), ?_, ?_, ?_⟩
      · simp [holFirstStep_tau]
      · simp
      · exact ⟨rfl, u, rfl, rfl⟩
  | vis e g =>
      obtain ⟨sname, conf, ws⟩ := e
      right
      rcases hres : fs.1 sname fs2 conf ws with ⟨fs', ws'⟩ | outcome
      · by_cases hlen : ws.length = ws'.length
        · refine ⟨lcons { name := sname, configuration := conf, bytes := ws.zip ws' } lnil,
            (fs', holUnfold f (g (.inl (.inr ws')))), (fs', g (.inl (.inr ws'))), ?_, ?_, ?_⟩
          · simp [holFirstStep_vis, hs, hres, hlen]
          · simp [holFirstStep_vis, hs, hres, hlen]
          · exact ⟨rfl, g (.inl (.inr ws')), rfl, rfl⟩
        · refine ⟨lnil, (fs2, holUnfold f (g (.inl (.inl HolFfiOutcome.failed)))),
            (fs2, g (.inl (.inl HolFfiOutcome.failed))), ?_, ?_, ?_⟩
          · simp [holFirstStep_vis, hs, hres, hlen]
          · simp [holFirstStep_vis, hs, hres, hlen]
          · exact ⟨rfl, g (.inl (.inl HolFfiOutcome.failed)), rfl, rfl⟩
      · refine ⟨lnil, (fs2, holUnfold f (g (.inl (.inl outcome)))),
          (fs2, g (.inl (.inl outcome))), ?_, ?_, ?_⟩
        · simp [holFirstStep_vis, hs, hres]
        · simp [holFirstStep_vis, hs, hres]
        · exact ⟨rfl, g (.inl (.inl outcome)), rfl, rfl⟩

/-- HOL `trace_prefix_bind_div` (`pan_itreePropsScript.sml:430-446`): binding a
    divergent tree leaves the FFI trace unchanged. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_bind_div" 430
  (words_as_type_indexed_bitvec)]
theorem holTracePrefixBindDiv {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
    (k : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
      HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs t → holTracePrefix fs (holBind t k) = holTracePrefix fs t := by
  intro hd
  unfold holTracePrefix
  congr 1
  refine (lunfold_bisimulation ?_ ?_ (fs.2, holBind t k) (fs.2, t)).mpr ?_
  refine ⟨fun y1 y2 => y1 = (y2.1, holBind y2.2 k) ∧ holDiv (fs.1, y2.1) y2.2,
    ⟨rfl, hd⟩, ?_⟩
  rintro y1 ⟨y2a, y2b⟩ ⟨hy1, hdiv⟩
  subst hy1
  cases hs : holFirstStep y2b with
  | ret r =>
      exfalso
      have h0 := hdiv 0 r
      rw [ret_of_holFirstStep hs, holLtreeRet] at h0
      exact h0 rfl
  | tau u =>
      right
      refine ⟨lnil, (y2a, holBind u k), (y2a, u), ?_, ?_, ?_⟩
      · rw [tau_of_holFirstStep hs, holBind_tau, holFirstStep_tau]
      · rw [tau_of_holFirstStep hs]
      · rw [tau_of_holFirstStep hs] at hdiv
        exact ⟨rfl, (holDivTau (fs.1, y2a) u).mp hdiv⟩
  | vis e g =>
      right
      rw [vis_of_holFirstStep hs, holBind_vis, holFirstStep_vis]
      rw [vis_of_holFirstStep hs] at hdiv
      dsimp only
      cases hm : fs.1 e.1 y2a e.2.1 e.2.2 with
      | ret fs' ws' =>
          dsimp only
          by_cases hlen : e.2.2.length = ws'.length
          · refine ⟨lcons { name := e.1, configuration := e.2.1, bytes := e.2.2.zip ws' } lnil,
              (fs', holBind (g (.inl (.inr ws'))) k), (fs', g (.inl (.inr ws'))),
              ?_, ?_, ?_⟩
            · rw [ite_eq_right (by simp [hlen])]
            · rw [ite_eq_right (by simp [hlen])]
            · refine ⟨rfl, ?_⟩
              have hstep : holLtree (γ := PanItreePayload width) (fs.1, y2a)
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) (fs.1, fs')
                    (g (.inl (.inr ws')))) := by
                have h2 := holLtreeVis (fs.1, y2a) e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [ite_eq_left hlen] at h2
                exact h2
              exact holDivTauStep (fs.1, y2a) (fs.1, fs')
                (vis (e.1, e.2.1, e.2.2) g) (g (.inl (.inr ws'))) hdiv hstep
          · refine ⟨lnil, (y2a, holBind (g (.inl (.inl .failed))) k),
              (y2a, g (.inl (.inl .failed))), ?_, ?_, ?_⟩
            · rw [ite_eq_left hlen]
            · rw [ite_eq_left hlen]
            · refine ⟨rfl, ?_⟩
              have hstep : holLtree (γ := PanItreePayload width) (fs.1, y2a)
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) (fs.1, y2a)
                    (g (.inl (.inl .failed)))) := by
                have h2 := holLtreeVis (fs.1, y2a) e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [ite_eq_right hlen] at h2
                exact h2
              exact holDivTauStep (fs.1, y2a) (fs.1, y2a)
                (vis (e.1, e.2.1, e.2.2) g) (g (.inl (.inl .failed))) hdiv hstep
      | final o =>
          dsimp only
          refine ⟨lnil, (y2a, holBind (g (.inl (.inl o))) k), (y2a, g (.inl (.inl o))),
            ?_, ?_, ?_⟩
          · rfl
          · rfl
          · refine ⟨rfl, ?_⟩
            have hstep : holLtree (γ := PanItreePayload width) (fs.1, y2a)
                (vis (e.1, e.2.1, e.2.2) g) =
                tau (holLtree (γ := PanItreePayload width) (fs.1, y2a)
                  (g (.inl (.inl o)))) := by
              have h2 := holLtreeVis (fs.1, y2a) e.1 e.2.1 e.2.2 g
              simp only [hm] at h2
              exact h2
            exact holDivTauStep (fs.1, y2a) (fs.1, y2a)
              (vis (e.1, e.2.1, e.2.2) g) (g (.inl (.inl o))) hdiv hstep

/-- HOL `trace_prefix_bind_append` (`pan_itreePropsScript.sml:405-421`): when
    the head reaches a `Ret` in finitely many `Tau` steps, the trace of the
    bind is the trace of the head followed by the trace of the continuation
    under the state the head ended in. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_bind_append"
  (words_as_type_indexed_bitvec) (hol_choice_inhabitants := [σ])]
theorem holTracePrefixBindAppend {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
    (r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width))
    (k : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
      HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    (∃ n : Nat, holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r)) →
      holTracePrefix fs (holBind t k) =
        lappendHOL (holTracePrefix fs t)
          (holTracePrefix (fs.1, (holCompFfi fs t).2) (k r)) := by
  rintro ⟨n, hn⟩
  revert fs t r k
  induction n with
  | zero =>
      intro fs t r k hn
      simp only [Function.iterate_zero, id_eq] at hn
      cases hs : holFirstStep t with
      | ret r0 =>
          rw [ret_of_holFirstStep hs] at hn ⊢
          rw [holLtreeRet] at hn
          have hr : r0 = r := (itree_11.1 _ _).mp hn
          rw [hr, holBind_ret, (holTracePrefixSimps fs).1 r, (holCompFfiSimps fs).1 r,
            lappendHOL_spec.1]
      | tau u =>
          rw [tau_of_holFirstStep hs, holLtreeTau] at hn
          exact absurd hn.symm (itree_distinct.1 r _)
      | vis e g =>
          obtain ⟨s, c, ws⟩ := e
          rw [vis_of_holFirstStep hs] at hn
          rw [(holLtreeSimps (γ₁ := PanItreePayload width) (γ₂ := PanItreePayload width)
            (γ₃ := PanItreePayload width) fs).2.2 s c ws g] at hn
          cases hm : fs.1 s fs.2 c ws with
          | ret fs' ws' =>
              simp only [hm] at hn
              split_ifs at hn
              · exact absurd hn.symm (itree_distinct.1 r _)
              · exact absurd hn.symm (itree_distinct.1 r _)
          | final outcome =>
              simp only [hm] at hn
              exact absurd hn.symm (itree_distinct.1 r _)
  | succ n ih =>
      intro fs t r k hn
      rw [Function.iterate_succ_apply'] at hn
      cases hs : holFirstStep t with
      | ret r0 =>
          rw [ret_of_holFirstStep hs, holLtreeRet] at hn
          exact absurd hn (itree_distinct.1 r0 _)
      | tau u =>
          rw [tau_of_holFirstStep hs] at hn ⊢
          rw [holLtreeTau] at hn
          rw [holBind_tau, (holTracePrefixSimps fs).2.1 u,
            (holTracePrefixSimps fs).2.1 (holBind u k), (holCompFfiSimps fs).2.1 u]
          exact ih fs u r k ((itree_11.2.1 _ _).mp hn)
      | vis e g =>
          obtain ⟨s, c, ws⟩ := e
          rw [vis_of_holFirstStep hs] at hn ⊢
          rw [(holLtreeSimps (γ₁ := PanItreePayload width) (γ₂ := PanItreePayload width)
            (γ₃ := PanItreePayload width) fs).2.2 s c ws g] at hn
          rw [holBind_vis, (holTracePrefixSimps fs).2.2 s c ws (fun a => holBind (g a) k),
            (holTracePrefixSimps fs).2.2 s c ws g, (holCompFfiSimps fs).2.2 s c ws g]
          cases hm : fs.1 s fs.2 c ws with
          | ret fs' ws' =>
              simp only [hm] at hn ⊢
              by_cases hlen : ws.length = ws'.length
              · rw [ite_eq_left hlen] at hn
                have hne : ¬ (ws.length ≠ ws'.length) := by simp [hlen]
                simp only [ite_eq_right hne, ite_eq_left hlen, lappendHOL_spec.2]
                rw [ih (fs.1, fs') (g (.inl (.inr ws'))) r k ((itree_11.2.1 _ _).mp hn)]
              · rw [ite_eq_right hlen] at hn
                have hne : ws.length ≠ ws'.length := by simp [hlen]
                simp only [ite_eq_left hne, ite_eq_right hlen]
                exact ih fs (g (.inl (.inl .failed))) r k ((itree_11.2.1 _ _).mp hn)
          | final outcome =>
              simp only [hm] at hn ⊢
              exact ih fs (g (.inl (.inl outcome))) r k ((itree_11.2.1 _ _).mp hn)

end Flapjack
