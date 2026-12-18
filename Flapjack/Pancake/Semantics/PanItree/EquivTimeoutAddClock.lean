module

public import Flapjack.Pancake.Semantics.PanItree.EquivNondivImp
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockIoEventsMono

@[expose] public section

/-!
# `pan_itreeEquivProof`: a finite `ltree` run from a timeout adds enough clock

HOL `pan_itreeEquivProofScript.sml:923` `nondiv_timeout_add_clock`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (ProgHOL)
open PanSemStateFiniteExact

/-- HOL `nondiv_timeout_add_clock` (`pan_itreeEquivProofScript.sml:923`):
    when the evaluation at `s.clock` times out but the `ltree` observation
    reaches a finite `Ret`, a larger clock produces a non-timeout evaluation
    whose result is the `Ret` payload and whose FFI event log extends the
    timeout run's log. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "nondiv_timeout_add_clock" 923 (words_as_type_indexed_bitvec)]
theorem holNondivTimeoutAddClock {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (t : PanSemStateFiniteExact width σ) (fs : HolFst σ) (n : Nat)
    (r : PanItreePayload width)
    (h : evaluateHOLFiniteState s p = (some .timeOut, t) ∧
      holLtree (γ := PanItreePayload width) fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
          (tau^[n]) (ret r) ∧
      fs.1 = s.ffi.oracle ∧ fs.2 = s.ffi.ffiState) :
    ∃ (k : Nat) (q : Option (PanSemResultExact width))
      (t' : PanSemStateFiniteExact width σ),
      evaluateHOLFiniteState { s with clock := s.clock + k } p = (q, t') ∧
      r = .inr (q, bstHOL t') ∧
      q ≠ some .timeOut ∧
      ∃ l : List HolIoEvent, t'.ffi.ioEvents = t.ffi.ioEvents ++ l := by
  rcases h with ⟨hEvalTimeOut, hTree, hfs1, hfs2⟩
  obtain ⟨x, hx⟩ := holNondivINR fs p (bstHOL s) n r hTree
  rcases x with ⟨res, tb⟩
  have hfs : fs = (s.ffi.oracle, s.ffi.ffiState) := Prod.ext hfs1 hfs2
  rw [hfs, hx] at hTree
  obtain ⟨K, t', hEvalK, hbst, hnt⟩ := holNondivImpEvaluate s p n res tb hTree
  have hKgt : s.clock < K := by
    by_contra hlt
    push Not at hlt
    let kd := s.clock - K
    have hEqClock : K + kd = s.clock := Nat.add_sub_of_le hlt
    have hstate :
        ({ { s with clock := K } with clock := K + kd } :
          PanSemStateFiniteExact width σ) = s := by
      cases s
      simp [hEqClock]
    have hAdd := evalAddClockEq p { s with clock := K } res t' kd
      ⟨hEvalK, hnt⟩
    rw [hstate] at hAdd
    have hres : res = some .timeOut := by
      have hp := hAdd
      rw [hEvalTimeOut] at hp
      exact ((Prod.mk.inj hp).1).symm
    exact hnt hres
  let k := K - s.clock
  have hKclock : s.clock + k = K := Nat.add_sub_of_le (le_of_lt hKgt)
  have hEvalNew :
      evaluateHOLFiniteState { s with clock := s.clock + k } p = (res, t') := by
    rw [hKclock]
    exact hEvalK
  have hpref : t.ffi.ioEvents <+: t'.ffi.ioEvents := by
    have hmono := panPropsEvaluateAddClockIoEventsMono p s k
    rw [hEvalTimeOut, hKclock, hEvalK] at hmono
    exact hmono
  obtain ⟨l, hl⟩ := hpref
  refine ⟨k, res, t', hEvalNew, ?_, hnt, l, hl.symm⟩
  rw [hx]
  rw [← hbst]

end Flapjack
