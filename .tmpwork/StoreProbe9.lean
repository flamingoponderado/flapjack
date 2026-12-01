import Flapjack.Pancake.Semantics.PanItree.EquivMrec

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

example {width : Nat} {σ : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ)
    (s' : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState (extHOL s' k ffi)
      (.store destination source) = (res, t)) :
    ∃ n, hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.store destination source, s).1 s' =
      tau^[n] (ret (.inr (res, bstHOL t))) := by
  classical
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_store] at hEval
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
          simp only [hd, hs] at hEval
          rw [memStoresExt s' k ffi address (flattenHOL value)] at hEval
          trace_state
          sorry
    | rStruct fields => simp only [hd] at hEval
    | nStruct name fields => simp only [hd] at hEval
