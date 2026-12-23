module

public import Flapjack.Pancake.Semantics.PanItree.Equiv
public import Flapjack.Pancake.Semantics.PanItree.EquivBoundedTrace
public import Flapjack.Pancake.Semantics.PanItree.EquivNondivEval
public import Flapjack.Pancake.Semantics.PanItree.EquivNondivImp
public import Flapjack.Pancake.Semantics.PanItree.EquivTimeoutLPREFIX
public import Flapjack.Pancake.Semantics.PanItree.NondivInr

@[expose] public section

/-!
# `pan_itreeEquivProof`: the functional semantics is `itree` behaviour

HOL `pan_itreeEquivProofScript.sml:3135` `evaluate_to_itree`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (ProgHOL)
open Flapjack.Basis.Pure.MlString
open Flapjack.HolLList
open PanSemStateFiniteExact

private def EvalFailResult {width : Nat} [NeZero width]
    (r : Option (PanSemResultExact width)) : Prop :=
  match r with
  | some .timeOut => False
  | some (.finalFfi _) => False
  | some (.returned _) => False
  | _ => True

private theorem evalFailResult_spec {width : Nat} [NeZero width]
    {r : Option (PanSemResultExact width)} (h : EvalFailResult r) :
    r ≠ some .timeOut ∧ (∀ e, r ≠ some (.finalFfi e)) ∧
      (∀ v, r ≠ some (.returned v)) := by
  cases r with
  | none => simp [EvalFailResult] at h ⊢
  | some x =>
      cases x with
      | timeOut => simp [EvalFailResult] at h
      | finalFfi _ => simp [EvalFailResult] at h
      | returned _ => simp [EvalFailResult] at h
      | error => simp [EvalFailResult] at h ⊢
      | «break» => simp [EvalFailResult] at h ⊢
      | «continue» => simp [EvalFailResult] at h ⊢
      | «exception» _ _ => simp [EvalFailResult] at h ⊢

private theorem terminal_of_not_evalFailResult {width : Nat} [NeZero width]
    {r : Option (PanSemResultExact width)} (h : ¬ EvalFailResult r)
    (hnt : r ≠ some .timeOut) :
    (∃ e, r = some (.finalFfi e)) ∨ (∃ v, r = some (.returned v)) := by
  cases r with
  | none => exact False.elim (h (by simp [EvalFailResult]))
  | some x =>
      cases x with
      | timeOut => exact False.elim (hnt rfl)
      | finalFfi e => exact Or.inl ⟨e, rfl⟩
      | returned v => exact Or.inr ⟨v, rfl⟩
      | error => exact False.elim (h (by simp [EvalFailResult]))
      | «break» => exact False.elim (h (by simp [EvalFailResult]))
      | «continue» => exact False.elim (h (by simp [EvalFailResult]))
      | «exception» _ _ => exact False.elim (h (by simp [EvalFailResult]))

private theorem evalPair_ofPanSemFinite {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) (k : Nat) :
    PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
        { PanPropsEvalStateFiniteExact.ofPanSemFinite s with clock := k } p =
      ((evaluateHOLFiniteState { s with clock := k } p).1,
        PanPropsEvalStateFiniteExact.ofPanSemFinite
          (evaluateHOLFiniteState { s with clock := k } p).2) := by
  unfold PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
  rfl

private theorem evalClockEventsChain {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) :
    HolLList.lprefixChain (fun l : HolLList HolIoEvent => ∃ k : Nat,
      l = HolLList.fromList
        (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents) := by
  intro l1 l2 ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  rw [hk1, hk2]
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

private def FailPred {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) : Prop :=
  ∃ k : Nat,
    EvalFailResult (evaluateHOLFiniteState { s with clock := k } p).1

private def TermOutcome {width : Nat} [NeZero width]
    (r : Option (PanSemResultExact width)) (outcome : HolOutcome) : Prop :=
  match r with
  | some (.finalFfi e) => outcome = HolOutcome.ffiOutcome e
  | some (.returned _) => outcome = HolOutcome.success
  | _ => False

private theorem termOutcome_spec {width : Nat} [NeZero width]
    {r : Option (PanSemResultExact width)} {outcome : HolOutcome}
    (h : TermOutcome r outcome) :
    r ≠ some .timeOut ∧
      ((∃ e, r = some (.finalFfi e) ∧ outcome = HolOutcome.ffiOutcome e) ∨
        (∃ v, r = some (.returned v) ∧ outcome = HolOutcome.success)) := by
  cases r with
  | none => simp only [TermOutcome] at h
  | some x =>
      cases x with
      | timeOut => simp only [TermOutcome] at h
      | finalFfi e =>
          simp only [TermOutcome] at h
          exact ⟨by simp, Or.inl ⟨e, rfl, h⟩⟩
      | returned v =>
          simp only [TermOutcome] at h
          exact ⟨by simp, Or.inr ⟨v, rfl, h⟩⟩
      | error => simp only [TermOutcome] at h
      | «break» => simp only [TermOutcome] at h
      | «continue» => simp only [TermOutcome] at h
      | «exception» _ _ => simp only [TermOutcome] at h

private def EvalTerm {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : HolBehaviour) : Prop :=
  ∃ (k : Nat) (t : PanSemStateFiniteExact width σ)
    (r : Option (PanSemResultExact width)) (outcome : HolOutcome),
    evaluateHOLFiniteState { s with clock := k } p = (r, t) ∧
      TermOutcome r outcome ∧ res = HolBehaviour.terminate outcome t.ffi.ioEvents

private theorem evalClockResult_eq {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    {k1 k2 : Nat} {r1 r2 : Option (PanSemResultExact width)}
    {t1 t2 : PanSemStateFiniteExact width σ}
    (h1 : evaluateHOLFiniteState { s with clock := k1 } p = (r1, t1))
    (hnt1 : r1 ≠ some .timeOut)
    (h2 : evaluateHOLFiniteState { s with clock := k2 } p = (r2, t2))
    (hnt2 : r2 ≠ some .timeOut) :
    r1 = r2 ∧ t1.ffi.ioEvents = t2.ffi.ioEvents := by
  rcases Nat.le_total k1 k2 with hle | hle
  · obtain ⟨d, hk2⟩ := Nat.exists_eq_add_of_le hle
    subst hk2
    have hadd := panPropsEvaluateAddClockEq p { s with clock := k1 } r1 t1 d ⟨h1, hnt1⟩
    have hstate :
        ({ { s with clock := k1 } with clock := k1 + d } :
          PanSemStateFiniteExact width σ) = { s with clock := k1 + d } := by
      cases s
      rfl
    rw [hstate] at hadd
    rw [hadd] at h2
    obtain ⟨hr, ht⟩ := Prod.mk.inj h2
    refine ⟨hr, ?_⟩
    rw [← ht]
  · obtain ⟨d, hk1⟩ := Nat.exists_eq_add_of_le hle
    subst hk1
    have hadd := panPropsEvaluateAddClockEq p { s with clock := k2 } r2 t2 d ⟨h2, hnt2⟩
    have hstate :
        ({ { s with clock := k2 } with clock := k2 + d } :
          PanSemStateFiniteExact width σ) = { s with clock := k2 + d } := by
      cases s
      rfl
    rw [hstate] at hadd
    rw [hadd] at h1
    obtain ⟨hr, ht⟩ := Prod.mk.inj h1
    refine ⟨hr.symm, ?_⟩
    rw [← ht]

private theorem evalTerm_unique {width : Nat} {σ : Type} [NeZero width]
    {p : ProgHOL width} {s : PanSemStateFiniteExact width σ}
    {res1 res2 : HolBehaviour} (h1 : EvalTerm p s res1) (h2 : EvalTerm p s res2) :
    res1 = res2 := by
  rcases h1 with ⟨k1, t1, r1, o1, hF1, hRec1, rfl⟩
  rcases h2 with ⟨k2, t2, r2, o2, hF2, hRec2, rfl⟩
  obtain ⟨hnt1, hcases1⟩ := termOutcome_spec hRec1
  obtain ⟨hnt2, hcases2⟩ := termOutcome_spec hRec2
  obtain ⟨hr, hio⟩ := evalClockResult_eq p s hF1 hnt1 hF2 hnt2
  rcases hcases1 with ⟨e1, hr1, ho1⟩ | ⟨v1, hr1, ho1⟩
  · rcases hcases2 with ⟨e2, hr2, ho2⟩ | ⟨v2, hr2, ho2⟩
    · rw [← hr, hr1] at hr2
      simp only [Option.some.injEq, PanSemResultExact.finalFfi.injEq] at hr2
      rw [ho1, ho2, hio, hr2]
    · rw [← hr, hr1] at hr2
      simp at hr2
  · rcases hcases2 with ⟨e2, hr2, ho2⟩ | ⟨v2, hr2, ho2⟩
    · rw [← hr, hr1] at hr2
      simp at hr2
    · rw [ho1, ho2, hio]

private theorem treeResult_unique {width : Nat} {σ : Type} [NeZero width]
    {fs : HolFst σ} {p : ProgHOL width} {s : PanBStateFiniteExact width}
    {r1 r2 : Option (PanSemResultExact width)}
    {n1 n2 : Nat} {s1 s2 : PanBStateFiniteExact width}
    (h1 : holLtree (γ := PanItreePayload width) fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) =
        (tau^[n1]) (ret (.inr (r1, s1))))
    (h2 : holLtree (γ := PanItreePayload width) fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) =
        (tau^[n2]) (ret (.inr (r2, s2)))) :
    r1 = r2 := by
  have hmix : (tau^[n1]) (ret (.inr (r1, s1) : PanItreePayload width)) =
      (tau^[n2]) (ret (.inr (r2, s2) : PanItreePayload width)) :=
    h1.symm.trans h2
  have hpay : (.inr (r1, s1) : PanItreePayload width) = .inr (r2, s2) :=
    tauIterRetEq hmix
  injection hpay with hp
  exact congrArg Prod.fst hp

private theorem lnth_fromList {α : Type} (i : Nat) (l : List α) :
    HolLList.lnth i (HolLList.fromList l) = l[i]? := by
  rw [HolLList.lnth_eq_rep, HolLList.fromList_rep]

private theorem traceToList_of_evalTrace {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (t : PanSemStateFiniteExact width σ)
    (hTrace : HolLList.fromList t.ffi.ioEvents =
      HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents)
        (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)))) :
    ∃ io : List HolIoEvent,
      (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))).toList =
        some io ∧
      s.ffi.ioEvents ++ io = t.ffi.ioEvents := by
  let tr := holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))
  have hfin : HolLList.LFinite (HolLList.fromList t.ffi.ioEvents) :=
    HolLList.lfinite_fromList t.ffi.ioEvents
  rw [hTrace] at hfin
  have hfinTr : HolLList.LFinite tr :=
    (HolLList.lfinite_lappendHOL _ _).mp hfin |>.2
  obtain ⟨io, hio⟩ := HolLList.toList_of_LFinite hfinTr
  have hfrom : HolLList.fromList io = tr := by
    have h := HolLList.fromList_toList hfinTr
    have hget : (tr.toList.get
        (Option.isSome_iff_ne_none.mpr
          (HolLList.toList_ne_none_of_LFinite hfinTr))) = io := by
      simp [hio]
    rw [hget] at h
    exact h
  have hEq := hTrace
  change HolLList.fromList t.ffi.ioEvents =
    HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr at hEq
  rw [← hfrom, HolLList.lappendHOL_fromList] at hEq
  have hioeq : t.ffi.ioEvents = s.ffi.ioEvents ++ io :=
    (HolLList.fromList_inj _ _).mp hEq
  exact ⟨io, hio, hioeq.symm⟩

private theorem holDiv_of_not_treeRet {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (hno : ¬ ∃ (r : Option (PanSemResultExact width)) (n : Nat)
        (s' : PanBStateFiniteExact width),
      holLtree (γ := PanItreePayload width) fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) =
        (tau^[n]) (ret (.inr (r, s')))) :
    holDiv fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) := by
  intro n r hRet
  obtain ⟨x, hx⟩ := holNondivINR fs p s n r hRet
  apply hno
  refine ⟨x.1, n, x.2, ?_⟩
  rw [hx] at hRet
  simpa using hRet

open Classical in
private theorem evaluateBehaviour_def_eq {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) :
    evaluateBehaviour p s =
      if _ : FailPred p s then HolBehaviour.fail
      else
        match (if hterm : ∃ res : HolBehaviour, EvalTerm p s res then
          some (Classical.choose hterm) else none) with
        | some res => res
        | none => HolBehaviour.diverge
            (HolLList.buildLprefixLub (fun ll => ∃ k : Nat,
              ll = HolLList.fromList
                (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents)) := by
  classical
  unfold evaluateBehaviour FailPred EvalFailResult EvalTerm TermOutcome
  rfl

open Classical in
private theorem itreeBehaviour_def_eq {σ : Type} {width : Nat} [NeZero width]
    (pre : List HolIoEvent) (fs : HolFst σ) (p : ProgHOL width)
    (state : PanBStateFiniteExact width) :
    itreeBehaviour pre fs p state =
      match (if hsome : ∃ r : Option (PanSemResultExact width), ∃ n s',
          holLtree (γ := PanItreePayload width) fs
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state) =
            (tau^[n]) (ret (.inr (r, s'))) then
          some (Classical.choose hsome) else none) with
      | some (some (PanSemResultExact.finalFfi e)) =>
          match (holTracePrefix fs
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state)).toList with
          | none => HolBehaviour.fail
          | some io => HolBehaviour.terminate (HolOutcome.ffiOutcome e) (pre ++ io)
      | some (some (PanSemResultExact.returned _)) =>
          match (holTracePrefix fs
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state)).toList with
          | none => HolBehaviour.fail
          | some io => HolBehaviour.terminate HolOutcome.success (pre ++ io)
      | some _ => HolBehaviour.fail
      | none => HolBehaviour.diverge
          (HolLList.lappendHOL (HolLList.fromList pre)
            (holTracePrefix fs
              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state))) := by
  classical
  unfold itreeBehaviour
  dsimp only
  rw [holTracePrefix0EqTracePrefix]
  rfl

private theorem evalClockEvent_prefix_of_holDiv {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (hdiv : holDiv (s.ffi.oracle, s.ffi.ffiState)
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)))
    (k : Nat) :
    HolLList.lprefix
      (HolLList.fromList
        (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents)
      (HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents)
        (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)))) := by
  cases hEval : evaluateHOLFiniteState { s with clock := k } p with
  | mk rk tk =>
      by_cases hto : rk = some .timeOut
      · rw [hto] at hEval
        have hdivK : holDiv
            (({ s with clock := k } : PanSemStateFiniteExact width σ).ffi.oracle,
              ({ s with clock := k } : PanSemStateFiniteExact width σ).ffi.ffiState)
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p
              (bstHOL { s with clock := k })) := by
          simpa only [bstHOL] using hdiv
        have hpref := holTimeoutDivLPREFIX p { s with clock := k } tk ⟨hEval, hdivK⟩
        simpa only [bstHOL] using hpref
      · obtain ⟨n, hn⟩ :=
          holEvaluateImpNondiv p { s with clock := k } rk tk ⟨hEval, hto⟩
        exact False.elim (hdiv n (.inr (rk, bstHOL tk))
          (by simpa only [bstHOL] using hn))

private theorem evalClock_lprefixLub_of_holDiv {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (hdiv : holDiv (s.ffi.oracle, s.ffi.ffiState)
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))) :
    HolLList.lprefixLub
      (fun ll : HolLList HolIoEvent => ∃ k : Nat,
        ll = HolLList.fromList
          (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents)
      (HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents)
        (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)))) := by
  let tr := holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))
  refine ⟨?_, ?_⟩
  · intro ll hll
    rcases hll with ⟨k, rfl⟩
    exact evalClockEvent_prefix_of_holDiv p s hdiv k
  · intro ub hub
    by_cases hunb : ∀ n : Nat, ∃ k : Nat,
        n < (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents.length
    · apply (HolLList.lprefix_lnth_iff _ _).mpr
      intro i v hv
      obtain ⟨k, hik⟩ := hunb i
      let lk : List HolIoEvent :=
        (evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents
      have hprefSmall : HolLList.lprefix (HolLList.fromList lk)
          (HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr) :=
        evalClockEvent_prefix_of_holDiv p s hdiv k
      have hlnk : HolLList.lnth i (HolLList.fromList lk) = some lk[i] := by
        rw [lnth_fromList, List.getElem?_eq_getElem hik]
      have hv' := HolLList.lprefix_lnth hprefSmall hlnk
      have hv_eq : lk[i] = v := by
        rw [hv'] at hv
        exact Option.some.inj hv
      have hprefUb : HolLList.lprefix (HolLList.fromList lk) ub := hub _ ⟨k, rfl⟩
      have hlnUb := HolLList.lprefix_lnth hprefUb hlnk
      rw [hlnUb, hv_eq]
    · push Not at hunb
      obtain ⟨n, hn⟩ := hunb
      have hless : ∀ k : Nat, ¬ lessOpt n
          (some ((evaluateHOLFiniteState { s with clock := k } p).2.ffi.ioEvents.length)) := by
        intro k
        simpa [lessOpt] using hn k
      obtain ⟨k', hstab⟩ := notLessOptLemma n p s hless
      let x : PanSemStateFiniteExact width σ := { s with clock := k' }
      have hclockEq : ∀ j : Nat, k' < j →
          (evaluateHOLFiniteState { s with clock := k' } p).2.ffi.ioEvents =
            (evaluateHOLFiniteState { s with clock := j } p).2.ffi.ioEvents := by
        intro j hj
        have hlen := hstab j (le_of_lt hj)
        have hpre := panPropsEvaluateAddClockIoEventsMono p
          { s with clock := k' } (j - k')
        have hstate : ({ { s with clock := k' } with clock := k' + (j - k') } :
            PanSemStateFiniteExact width σ) = { s with clock := j } := by
          rw [show k' + (j - k') = j by omega]
        rw [hstate] at hpre
        exact hpre.eq_of_length hlen.symm
      have hxstable : ∀ k : Nat,
          (evaluateHOLFiniteState x p).2.ffi.ioEvents =
            (evaluateHOLFiniteState { x with clock := k + x.clock } p).2.ffi.ioEvents := by
        intro k
        cases k with
        | zero =>
            have hx : ({ x with clock := 0 + x.clock } :
                PanSemStateFiniteExact width σ) = x := by
              dsimp only [x]
              rw [show 0 + k' = k' by omega]
            rw [hx]
        | succ m =>
            have hj : k' < (m + 1) + x.clock := by
              dsimp only [x]
              omega
            have hEq := hclockEq ((m + 1) + x.clock) hj
            have hstate : ({ x with clock := (m + 1) + x.clock } :
                PanSemStateFiniteExact width σ) =
                { s with clock := (m + 1) + x.clock } := by
              dsimp only [x]
            rw [hstate]
            exact hEq
      have hdivX : holDiv (x.ffi.oracle, x.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL x)) := by
        simpa only [x, bstHOL] using hdiv
      have hBounded := holBoundedTraceEq p x ⟨hxstable, hdivX⟩
      have hBounded' : HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr =
          HolLList.fromList
            (evaluateHOLFiniteState { s with clock := k' } p).2.ffi.ioEvents := by
        simpa only [x, tr, bstHOL] using hBounded
      rw [hBounded']
      exact hub _ ⟨k', rfl⟩

/-- HOL `evaluate_to_itree` (`pan_itreeEquivProofScript.sml:3135`): the
    functional big-step semantics' observable behaviour equals the
    interaction-tree semantics' behaviour.

    Proof-length note: HOL's proof is about 97 lines; the Lean proof is about
    2x that length because the Hilbert-choice witnesses, the trace's
    `toList` finiteness, and the prefix-LUB lower-bound case split are explicit.
    No premise or case is omitted. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_to_itree" 3135
  (words_as_type_indexed_bitvec)]
theorem holEvaluateToItree {width : Nat} {σ : Type} [NeZero width]
    (prog : ProgHOL width) (s : PanSemStateFiniteExact width σ) :
    evaluateBehaviour prog s =
      itreeBehaviour s.ffi.ioEvents (s.ffi.oracle, s.ffi.ffiState)
        prog (bstHOL s) := by
  classical
  rw [evaluateBehaviour_def_eq,
    itreeBehaviour_def_eq (pre := s.ffi.ioEvents)
      (fs := (s.ffi.oracle, s.ffi.ffiState)) (p := prog) (state := bstHOL s)]
  let fs : HolFst σ := (s.ffi.oracle, s.ffi.ffiState)
  let tree : PanItreeTree width :=
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) prog (bstHOL s)
  let tr : HolLList HolIoEvent := holTracePrefix fs tree
  change (if _ : FailPred prog s then HolBehaviour.fail
      else
        match (if hterm : ∃ res : HolBehaviour, EvalTerm prog s res then
          some (Classical.choose hterm) else none) with
        | some res => res
        | none => HolBehaviour.diverge
            (HolLList.buildLprefixLub (fun ll => ∃ k : Nat,
              ll = HolLList.fromList
                (evaluateHOLFiniteState { s with clock := k } prog).2.ffi.ioEvents)))
    = match (if hsome : ∃ r : Option (PanSemResultExact width), ∃ n s',
        holLtree (γ := PanItreePayload width) fs tree = (tau^[n]) (ret (.inr (r, s'))) then
        some (Classical.choose hsome) else none) with
      | some (some (PanSemResultExact.finalFfi e)) =>
          match tr.toList with
          | none => HolBehaviour.fail
          | some io => HolBehaviour.terminate (HolOutcome.ffiOutcome e)
              (s.ffi.ioEvents ++ io)
      | some (some (PanSemResultExact.returned _)) =>
          match tr.toList with
          | none => HolBehaviour.fail
          | some io => HolBehaviour.terminate HolOutcome.success
              (s.ffi.ioEvents ++ io)
      | some _ => HolBehaviour.fail
      | none => HolBehaviour.diverge
          (HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr)
  by_cases hfail : FailPred prog s
  · rw [dite_eq_left hfail]
    obtain ⟨k0, hk0⟩ := hfail
    cases hF0 : evaluateHOLFiniteState { s with clock := k0 } prog with
    | mk r0 t0 =>
        have hk0' : EvalFailResult r0 := by
          simpa only [hF0] using hk0
        obtain ⟨h0nt, h0ffi, h0ret⟩ := evalFailResult_spec hk0'
        by_cases hsome : ∃ r : Option (PanSemResultExact width), ∃ n s',
            holLtree (γ := PanItreePayload width) fs tree =
              (tau^[n]) (ret (.inr (r, s')))
        · rw [dite_eq_left hsome]
          have hsomeCopy := hsome
          obtain ⟨r0t, n0, s0, hL0⟩ := hsomeCopy
          obtain ⟨nc, sc, hc⟩ := Classical.choose_spec hsome
          have hrstar : Classical.choose hsome = r0t := treeResult_unique hc hL0
          rw [hrstar]
          obtain ⟨k1, t1, hF1, _hbt1, hr0nt⟩ :=
            holNondivImpEvaluate s prog n0 r0t s0
              (by simpa only [fs, tree] using hL0)
          have hrEq : r0 = r0t :=
            (evalClockResult_eq prog s hF0 h0nt hF1 hr0nt).1
          have hfailR0t : EvalFailResult r0t := by
            rw [← hrEq]
            exact hk0'
          obtain ⟨hrnt, hrnffi, hrnret⟩ := evalFailResult_spec hfailR0t
          cases r0t with
          | none => simp
          | some x =>
              cases x with
              | timeOut => exact False.elim (hrnt rfl)
              | finalFfi e => exact False.elim (hrnffi e rfl)
              | returned v => exact False.elim (hrnret v rfl)
              | error => simp
              | «break» => simp
              | «continue» => simp
              | «exception» _ _ => simp
        · have hdivTree : holDiv fs tree := by
            have h := holDiv_of_not_treeRet fs prog (bstHOL s) (by
              intro h
              apply hsome
              rcases h with ⟨r, n, s', hL⟩
              exact ⟨r, n, s', by simpa only [tree] using hL⟩)
            simpa only [tree] using h
          have hdiv : holDiv (s.ffi.oracle, s.ffi.ffiState)
              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) prog
                (bstHOL s)) := by
            simpa only [fs, tree] using hdivTree
          obtain ⟨t, ht⟩ := holDivImpTimeout fs prog s ⟨hdiv, rfl, rfl⟩ k0
          rw [hF0] at ht
          have hr_timeout : r0 = some .timeOut := (Prod.mk.inj ht).1
          rw [hr_timeout] at hk0'
          exact False.elim hk0'
  · rw [dite_eq_right hfail]
    by_cases hsome : ∃ r : Option (PanSemResultExact width), ∃ n s',
        holLtree (γ := PanItreePayload width) fs tree =
          (tau^[n]) (ret (.inr (r, s')))
    · rw [dite_eq_left hsome]
      have hsomeCopy := hsome
      obtain ⟨r0t, n0, s0, hL0⟩ := hsomeCopy
      obtain ⟨nc, sc, hc⟩ := Classical.choose_spec hsome
      have hrstar : Classical.choose hsome = r0t := treeResult_unique hc hL0
      rw [hrstar]
      obtain ⟨k1, t1, hF1, _hbt1, hr0nt⟩ :=
        holNondivImpEvaluate s prog n0 r0t s0
          (by simpa only [fs, tree] using hL0)
      have hnotEF : ¬ EvalFailResult r0t := by
        intro hef
        apply hfail
        refine ⟨k1, ?_⟩
        rw [hF1]
        exact hef
      rcases terminal_of_not_evalFailResult hnotEF hr0nt with ⟨e, he⟩ | ⟨v, hv⟩
      · rw [he] at hF1 ⊢
        let outcome : HolOutcome := HolOutcome.ffiOutcome e
        let res : HolBehaviour := HolBehaviour.terminate outcome t1.ffi.ioEvents
        have hTermPos : ∃ res : HolBehaviour, EvalTerm prog s res := by
          refine ⟨res, k1, t1, some (.finalFfi e), outcome, hF1, ?_, rfl⟩
          rfl
        have hChoiceVal : Classical.choose hTermPos = res := by
          apply evalTerm_unique (Classical.choose_spec hTermPos)
          exact ⟨k1, t1, some (.finalFfi e), outcome, hF1, by rfl, rfl⟩
        rw [dite_eq_left hTermPos]
        dsimp only
        rw [hChoiceVal]
        have hTrace := holEvaluateNondivTraceEq prog { s with clock := k1 }
          (some (.finalFfi e)) t1 ⟨hF1, by simp⟩
        have hTrace' : HolLList.fromList t1.ffi.ioEvents =
            HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr := by
          simpa only [fs, tree, tr, bstHOL] using hTrace
        obtain ⟨io, hio, hioeq⟩ :=
          traceToList_of_evalTrace prog s t1 (by simpa only [tr] using hTrace')
        rw [hio]
        simpa only [outcome, res] using congrArg
          (fun l => HolBehaviour.terminate (HolOutcome.ffiOutcome e) l)
          hioeq.symm
      · rw [hv] at hF1 ⊢
        let outcome : HolOutcome := HolOutcome.success
        let res : HolBehaviour := HolBehaviour.terminate outcome t1.ffi.ioEvents
        have hTermPos : ∃ res : HolBehaviour, EvalTerm prog s res := by
          refine ⟨res, k1, t1, some (.returned v), outcome, hF1, ?_, rfl⟩
          rfl
        have hChoiceVal : Classical.choose hTermPos = res := by
          apply evalTerm_unique (Classical.choose_spec hTermPos)
          exact ⟨k1, t1, some (.returned v), outcome, hF1, by rfl, rfl⟩
        rw [dite_eq_left hTermPos]
        dsimp only
        rw [hChoiceVal]
        have hTrace := holEvaluateNondivTraceEq prog { s with clock := k1 }
          (some (.returned v)) t1 ⟨hF1, by simp⟩
        have hTrace' : HolLList.fromList t1.ffi.ioEvents =
            HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr := by
          simpa only [fs, tree, tr, bstHOL] using hTrace
        obtain ⟨io, hio, hioeq⟩ :=
          traceToList_of_evalTrace prog s t1 (by simpa only [tr] using hTrace')
        rw [hio]
        simpa only [outcome, res] using congrArg
          (fun l => HolBehaviour.terminate HolOutcome.success l)
          hioeq.symm
    · rw [dite_eq_right hsome]
      have hdivTree : holDiv fs tree := by
        have h := holDiv_of_not_treeRet fs prog (bstHOL s) (by
          intro h
          apply hsome
          rcases h with ⟨r, n, s', hL⟩
          exact ⟨r, n, s', by simpa only [tree] using hL⟩)
        simpa only [tree] using h
      have hdiv : holDiv (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) prog
            (bstHOL s)) := by
        simpa only [fs, tree] using hdivTree
      have htermNone : ¬ ∃ res : HolBehaviour, EvalTerm prog s res := by
        rintro ⟨res, k, t, r, outcome, hFk, hRec, hres⟩
        obtain ⟨hnt, _⟩ := termOutcome_spec hRec
        obtain ⟨n, hn⟩ :=
          holEvaluateImpNondiv prog { s with clock := k } r t ⟨hFk, hnt⟩
        apply hsome
        refine ⟨r, n, bstHOL t, ?_⟩
        simpa only [fs, tree, bstHOL] using hn
      rw [dite_eq_right htermNone]
      dsimp only
      have hlub := evalClock_lprefixLub_of_holDiv prog s hdiv
      have hlub' : HolLList.lprefixLub
          (fun ll : HolLList HolIoEvent => ∃ k : Nat,
            ll = HolLList.fromList
              (evaluateHOLFiniteState { s with clock := k } prog).2.ffi.ioEvents)
          (HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents) tr) := by
        simpa only [tr] using hlub
      have hchain := evalClockEventsChain prog s
      have hEqLub := (HolLList.build_prefix_lub_intro hchain).mp hlub'
      rw [hEqLub]

end Flapjack
