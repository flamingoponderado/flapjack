module

public import Flapjack.Pancake.Semantics.PanItree.Trace
public import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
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

end Flapjack
