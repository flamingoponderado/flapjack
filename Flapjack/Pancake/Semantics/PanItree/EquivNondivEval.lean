module

public import Flapjack.Pancake.Semantics.PanItree.EquivForwardComplete
public import Flapjack.Pancake.Semantics.PanItree.EquivFunpowRet
public import Flapjack.Pancake.Semantics.PanItree.NondivInr

@[expose] public section

/-!
# `pan_itreeEquivProof`: evaluation-to-tree and tree-to-evaluation facts

The first three consequences of the assembled forward specification (`evaluate
imp_nondiv`, `nondiv_evaluate`, `nondiv_evaluate'`).
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString

/-- HOL `evaluate_imp_nondiv` (`pan_itreeEquivProofScript.sml:286`): a
    non-timeout evaluation is a finite `Tau` run of the interaction-tree
    semantics to the corresponding `Ret` answer. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_imp_nondiv" 286
  (words_as_type_indexed_bitvec)]
theorem holEvaluateImpNondiv {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (h : PanSemStateFiniteExact.evaluateHOLFiniteState s p = (res, t) ∧
      res ≠ some .timeOut) :
    ∃ n, holLtree (γ := PanItreePayload width) (s.ffi.oracle, s.ffi.ffiState)
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
      (tau^[n]) (ret (.inr (res, bstHOL t))) := by
  rcases h with ⟨hEval, hnt⟩
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  obtain ⟨⟨n, hn⟩, -, -⟩ :=
    evalForwardSpec_all (width := width) (σ := σ) p s res t hEval hnt
  exact ⟨n, by simpa only [evalFst, evalTree] using hn⟩

/-- HOL `nondiv_evaluate` (`pan_itreeEquivProofScript.sml:27`): a finite `Tau`
    run of the interaction-tree semantics to `Ret (INR r)` matches the
    functional evaluation's answer, bstate projection and final host FFI
    state. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_evaluate" 27
  (words_as_type_indexed_bitvec)]
theorem holNondivEvaluate {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (p : ProgHOL width) (n : Nat)
    (r : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (k : Nat) (res : Option (PanSemResultExact width))
    (t : PanSemStateFiniteExact width σ)
    (h : holLtree (γ := PanItreePayload width) (s.ffi.oracle, s.ffi.ffiState)
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
        (tau^[n]) (ret (.inr r)) ∧
      PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := k } p =
        (res, t) ∧
      res ≠ some .timeOut) :
    res = r.1 ∧ bstHOL t = r.2 ∧
      t.ffi.ffiState =
        (letI : Nonempty σ := ⟨s.ffi.ffiState⟩
         (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))).2) := by
  rcases h with ⟨hLtree, hEval, hnt⟩
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  let st0 : PanSemStateFiniteExact width σ := { s with clock := k }
  have hspec := evalForwardSpec_all (width := width) (σ := σ) p st0 res t hEval hnt
  obtain ⟨⟨n', hn'⟩, hComp, -⟩ := hspec
  have hLn : holLtree (γ := PanItreePayload width) (s.ffi.oracle, s.ffi.ffiState)
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
      (tau^[n']) (ret (.inr (res, bstHOL t))) := by
    simpa only [evalFst, evalTree, st0, bstHOL] using hn'
  have hmix : (tau^[n]) (ret (Sum.inr r : PanItreePayload width)) =
      (tau^[n']) (ret (Sum.inr (res, bstHOL t) : PanItreePayload width)) := hLtree.symm.trans hLn
  have hpay : (Sum.inr r : PanItreePayload width) =
      (Sum.inr (res, bstHOL t) : PanItreePayload width) :=
    tauIterRetEq hmix
  have hrp : r = (res, bstHOL t) := by
    injection hpay with hr
  have hComp' : holCompFfi (s.ffi.oracle, s.ffi.ffiState)
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
      (ret (.inr (res, bstHOL t)), t.ffi.ffiState) := by
    simpa only [evalFst, evalTree, st0, bstHOL] using hComp
  have hcompSnd := congrArg Prod.snd hComp'
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg Prod.fst hrp).symm
  · exact (congrArg Prod.snd hrp).symm
  · exact hcompSnd.symm

/-- HOL `nondiv_evaluate'` (`pan_itreeEquivProofScript.sml:271`): the version of
    `nondiv_evaluate` with an explicit oracle/FFI-state pair `fs`. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_evaluate'" 271
  (words_as_type_indexed_bitvec)]
theorem holNondivEvaluate' {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (n : Nat) (r : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (k : Nat) (res : Option (PanSemResultExact width))
    (t : PanSemStateFiniteExact width σ)
    (h : holLtree (γ := PanItreePayload width) fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
        (tau^[n]) (ret (.inr r)) ∧
      PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := k } p =
        (res, t) ∧
      res ≠ some .timeOut ∧
      fs.1 = s.ffi.oracle ∧
      fs.2 = s.ffi.ffiState) :
    res = r.1 ∧ bstHOL t = r.2 ∧
      t.ffi.ffiState =
        (letI : Nonempty σ := ⟨fs.2⟩
         (holCompFfi fs
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))).2) := by
  rcases h with ⟨hLtree, hEval, hnt, hfs1, hfs2⟩
  have hfs : fs = (s.ffi.oracle, s.ffi.ffiState) := by
    rcases fs with ⟨ora, st⟩
    simp only at hfs1 hfs2
    rw [hfs1, hfs2]
  rw [hfs] at hLtree ⊢
  exact holNondivEvaluate s p n r k res t ⟨hLtree, hEval, hnt⟩

/-- HOL `div_imp_timeout` (`pan_itreeEquivProofScript.sml:788`): a diverging
    interaction-tree run makes every clocked evaluation time out. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "div_imp_timeout" 788
  (words_as_type_indexed_bitvec)]
theorem holDivImpTimeout {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (h : holDiv fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) ∧
      fs.1 = s.ffi.oracle ∧ fs.2 = s.ffi.ffiState) :
    ∀ k, ∃ t : PanSemStateFiniteExact width σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState { s with clock := k } p =
        (some .timeOut, t) := by
  rcases h with ⟨hdiv, hfs1, hfs2⟩
  have hfs : fs = (s.ffi.oracle, s.ffi.ffiState) := Prod.ext hfs1 hfs2
  rw [hfs] at hdiv
  intro k
  by_contra hno
  push Not at hno
  let st0 : PanSemStateFiniteExact width σ := { s with clock := k }
  cases hEval : PanSemStateFiniteExact.evaluateHOLFiniteState st0 p with
  | mk q u =>
      have hnt : q ≠ some .timeOut := by
        intro hq
        apply hno u
        rw [← hq]
        simpa [st0] using hEval
      obtain ⟨n, hn⟩ := holEvaluateImpNondiv p st0 q u ⟨by simpa [st0] using hEval, hnt⟩
      have hn' : holLtree (γ := PanItreePayload width)
          (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
          (tau^[n]) (ret (.inr (q, bstHOL u))) := by
        simpa [st0, bstHOL] using hn
      exact hdiv n (.inr (q, bstHOL u)) hn'

/-- HOL `evaluate_nondiv_trace_eq` (`pan_itreeEquivProofScript.sml:803`): a
    non-timeout evaluation's final FFI event list is the initial list appended
    with the interaction tree's trace prefix. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "evaluate_nondiv_trace_eq" 803 (words_as_type_indexed_bitvec)]
theorem holEvaluateNondivTraceEq {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (r : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (h : PanSemStateFiniteExact.evaluateHOLFiniteState s p = (r, t) ∧
      r ≠ some .timeOut) :
    HolLList.fromList t.ffi.ioEvents =
      HolLList.lappendHOL (HolLList.fromList s.ffi.ioEvents)
        (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))) := by
  rcases h with ⟨hEval, hnt⟩
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  obtain ⟨-, -, hTrace⟩ :=
    evalForwardSpec_all (width := width) (σ := σ) p s r t hEval hnt
  simpa only [evalFst, evalTree] using hTrace

end Flapjack
