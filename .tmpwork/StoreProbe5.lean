import Flapjack.Pancake.Semantics.PanItree.EquivMrec

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

set_option pp.explicit true in
example {width : Nat} {σ : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ)
    (s' : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState (extHOL s' k ffi) (.store destination source) = (res, t)) :
    True := by
  classical
  rw [evaluateHOLFiniteState_store] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) destination with
  | none => simp only [hd] at hEval
  | some d =>
    cases d with
    | val v =>
      cases v with
      | word address =>
        rw [evalExtClassicalMemaddrs s' k ffi source] at hEval
        cases hs : @evalBStateHOLFinite width ‹NeZero width› s'
            (fun a => Classical.propDecidable (s'.memaddrs a)) source with
        | none => simp only [hd, hs] at hEval
        | some value =>
          trace_state
          rw [memStoresExt s' k ffi address (flattenHOL value)] at hEval
          trace_state
          trivial
    | rStruct fields => simp only [hd] at hEval
    | nStruct name fields => simp only [hd] at hEval
