module

public import Flapjack.Pancake.Semantics.PanItree.Trace
public import Flapjack.Pancake.Semantics.PanItree.Handlers
public import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockIoEventsMono
public import Flapjack.Misc.LprefixLub
public import Flapjack.Basis.Pure.MlString

@[expose] public section

/-!
# `pan_itreeEquivProof`: the itree semantics against the functional semantics

Counterpart of `cakeml/pancake/proofs/pan_itreeEquivProofScript.sml`, the proof
that the interaction-tree semantics of `pan_itreeSemScript.sml` agrees with the
functional big-step semantics `panSem$evaluate`.  The declarations are ported in
source order; `evaluate` is `PanPropsEvalStateFiniteExact.evaluateHOLFinitePair`
and `ltree` is `holLtree`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (ProgHOL)
open Flapjack.Basis.Pure.MlString
open Flapjack.HolLList

/-- HOL `evaluate_invariant_oracle` (`pan_itreeEquivProofScript.sml:15-18`,
    `[local]`): the functional evaluator never changes the oracle. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_invariant_oracle" 15
  (words_as_type_indexed_bitvec)]
theorem holEvaluateInvariantOracle {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (t : PanPropsEvalStateFiniteExact width σ)
    (res : Option (PanSemResultExact width))
    (st : PanPropsEvalStateFiniteExact width σ)
    (h : PanPropsEvalStateFiniteExact.evaluateHOLFinitePair t p = (res, st)) :
    st.ffi.oracle = t.ffi.oracle :=
  (evaluateInvariantsHOLFinite p t res st h).2.2.2.2.2.2.2

/-- HOL `explode_eq_implode` (`pan_itreeEquivProofScript.sml:21-24`, `[local]`):
    exploding a string to a given character list is the same as imploding it
    from that list. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "explode_eq_implode" 21]
theorem holExplodeEqImplode {x : MlString} {y : List HolChar} :
    MlString.explode x = y ↔ x = MlString.implode y := by
  constructor
  · intro h
    rw [← h]
    exact MlString.implode_explode x
  · intro h
    rw [h]
    exact MlString.explode_implode y

/-- HOL `LFINITE_LAPPEND_EQ_NIL` (`pan_itreeEquivProofScript.sml:1244-1250`,
    marked there as a candidate move to `llistTheory`). -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "LFINITE_LAPPEND_EQ_NIL" 1244]
theorem holLfiniteLappendEqNil {α : Type} {ll : HolLList α} (hfin : LFinite ll)
    (l1 : HolLList α) :
    lappendHOL ll l1 = ll ↔ l1 = lnil := by
  constructor
  · intro h
    exact lfinite_lappendHOL_imp_lnil ll hfin l1 h
  · intro h
    rw [h]
    exact lappendHOL_nil_2nd ll

namespace PanItreeEquivSupport

/-- Canonical finite-support roundtrip for the four state map fields, used by the
    `fmap_as_finite_support` qualifier of the `evaluate`-based declaration below. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

end PanItreeEquivSupport

/-- HOL `not_less_opt_lemma` (`pan_itreeEquivProofScript.sml:1171-1210`, marked
    there as a candidate move to `panProps`): if the length of the observed trace
    of every clocked run is bounded by `n`, then it is eventually constant.  The
    proof is the HOL one: the length function is monotone (clock-increase prefix
    monotonicity), and a monotone sequence bounded by `n` cannot strictly
    increase `n + 1` times. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "not_less_opt_lemma" 1171
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem notLessOptLemma {width : Nat} {σ : Type} [NeZero width]
    (n : Nat) (prog : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (h : ∀ k, ¬ lessOpt n
        (some ((PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := k }
          prog).2.ffi.ioEvents.length))) :
    ∃ k', ∀ k, k' ≤ k →
      (PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := k }
        prog).2.ffi.ioEvents.length =
        (PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := k' }
          prog).2.ffi.ioEvents.length := by
  let f : Nat → Nat := fun x =>
    (PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := x }
      prog).2.ffi.ioEvents.length
  have hbound : ∀ k, f k ≤ n := by
    intro k
    have hk := h k
    simp only [f, lessOpt] at hk ⊢
    omega
  have hmono : ∀ k k', k ≤ k' → f k ≤ f k' := by
    intro k k' hkk
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hkk
    have hpre := panPropsEvaluateAddClockIoEventsMono prog { s with clock := k } extra
    have hlen := List.IsPrefix.length_le hpre
    simpa [f] using hlen
  have hstab : ∃ k, ∀ k' ≥ k, f k' ≤ f k := by
    by_contra hno
    push Not at hno
    choose g hg using hno
    let seq : Nat → Nat := fun i => (g^[i]) 0
    have hseq : ∀ i, f 0 + i ≤ f (seq i) := by
      intro i
      induction i with
      | zero => simp [seq]
      | succ i ih =>
        have hsucc : seq (i + 1) = g (seq i) := by
          simp [seq, Function.iterate_succ_apply']
        rw [hsucc]
        have hstep := (hg (seq i)).2
        omega
    have hbig := hseq (n + 1)
    have hle := hbound (seq (n + 1))
    omega
  obtain ⟨k₀, hk₀⟩ := hstab
  exact ⟨k₀, fun k hk => le_antisymm (hk₀ k hk) (hmono k₀ k hk)⟩

/-- HOL `pan_itreePropsScript.sml:512` `trace_prefix0_eq_trace_prefix`: the trace of
    the itree evaluator on a program and its starting bstate equals the trace of the
    `mrec h_prog (h_prog (p,s))` tree. (HOL's `evaluate_to_itree` restates this for
    `evaluate_behaviour`/`itree_behaviour`; that statement is still unported.) -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix0_eq_trace_prefix" 512
  (words_as_type_indexed_bitvec)]
theorem holTracePrefix0EqTracePrefix {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanBStateFiniteExact width) :
    holTracePrefix0 fs (hProgItreeEvaluate p s) =
      holTracePrefix fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) := by
  let F₁ : HolPtree width → HolItreeNext (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) (HolPtree width) :=
    fun tree => match holFirstStep tree with
      | .ret result => .ret (match result with
          | .inr r => r
          | .inl _ => (some .error, s))
      | .tau inner => .tau inner
      | .vis event continuation => .vis event (fun answer => continuation (.inl answer))
  let F₂ : HolPtree width → HolItreeNext (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) (HolPtree width) :=
    fun x => match holFirstStep x with
      | .ret r => .ret (match r with
          | .inl _ => (some .error, s)
          | .inr q => q)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y))
  have hF : F₁ = F₂ := by
    funext tree
    dsimp only [F₁, F₂]
    cases holFirstStep tree with
    | ret result =>
        cases result with
        | inl _ => rfl
        | inr _ => rfl
    | tau _ => rfl
    | vis _ _ => rfl
  rw [hProgItreeEvaluate]
  dsimp only
  show holTracePrefix0 fs
    (holUnfold F₁ (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s)) =
    holTracePrefix fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s)
  rw [hF]
  exact holTraceEqLemma fs (some .error, s)
    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s)

/-- HOL `evaluate_behaviour_def` (`pan_itreeEquivProofScript.sml:3084-3108`):
    the functional evaluator's observable behaviour.  `Fail` when some clock
    reaches a result that is not an observable terminal (`TimeOut`, `FinalFFI`
    or `Return`); otherwise the terminating run's outcome together with its
    event trace, or the least upper bound of the clock-indexed event prefixes.
    HOL writes `some res. …` as the Hilbert choice over `res`; the image of
    `UNIV` under the trace function is the predicate `∃k, ll = fromList …`. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_behaviour_def" 3084
  (words_as_type_indexed_bitvec)]
noncomputable def evaluateBehaviour {width : Nat} {σ : Type} [NeZero width]
    (program : ProgHOL width) (state : PanPropsEvalStateFiniteExact width σ) : HolBehaviour := by
  classical
  exact if hfail : ∃ k,
      (match (PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
          { state with clock := k } program).1 with
        | some .timeOut => False
        | some (.finalFfi _) => False
        | some (.returned _) => False
        | _ => True) then
    .fail
  else
    match (if hterm : ∃ res : HolBehaviour, ∃ k t r outcome,
        PanPropsEvalStateFiniteExact.evaluateHOLFinitePair { state with clock := k } program =
          (r, t) ∧
        (match r with
          | some (.finalFfi e) => outcome = .ffiOutcome e
          | some (.returned _) => outcome = .success
          | _ => False) ∧
        res = .terminate outcome t.ffi.ioEvents then
        some (Classical.choose hterm) else none) with
    | some res => res
    | none =>
        .diverge (HolLList.buildLprefixLub (fun ll => ∃ k,
          ll = HolLList.fromList
            (PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
              { state with clock := k } program).2.ffi.ioEvents))

/-- HOL `itree_behaviour_def` (`pan_itreeEquivProofScript.sml:3110-3135`):
    the interaction-tree semantics' observable behaviour.  The `some r.`
    choice asks whether the `ltree` observation of the `mrec` tree is a finite
    `Tau` run to `Ret (INR (r, s'))`; a `FinalFFI`/`Return` answer then
    terminates with the recorded prefix and trace, anything else fails, and a
    non-terminating observation diverges with the prefix prepended to the
    trace.  HOL's phantom answer type `'a ptree` is fixed here to the `mrec`
    tree's own answer type, which `ltree` never inspects. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "itree_behaviour_def" 3110
  (words_as_type_indexed_bitvec)]
noncomputable def itreeBehaviour {σ : Type} {width : Nat} [NeZero width]
    (pre : List HolIoEvent) (fs : HolFst σ)
    (program : ProgHOL width) (state : PanBStateFiniteExact width) : HolBehaviour := by
  classical
  let trace := holTracePrefix0 fs (hProgItreeEvaluate program state)
  let tree : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
    holLtree fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) program state)
  exact match (if hsome : ∃ r : Option (PanSemResultExact width), ∃ n s',
      tree = (tau^[n]) (ret (.inr (r, s'))) then some (Classical.choose hsome) else none) with
  | some (some (.finalFfi e)) =>
      match trace.toList with
      | none => .fail
      | some io => .terminate (.ffiOutcome e) (pre ++ io)
  | some (some (.returned _)) =>
      match trace.toList with
      | none => .fail
      | some io => .terminate .success (pre ++ io)
  | some _ => .fail
  | none => .diverge (HolLList.lappendHOL (HolLList.fromList pre) trace)

end Flapjack
