module

public import Flapjack.Pancake.Semantics.PanItree.Theorems

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) [h : DecidablePred s.memaddrs]
    (t : Nat) (ffi : HolFfiState σ) (e : ExpHOL width) (es : List (ExpHOL width)) :
    es.mapM (fun e => @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width›
        (extHOL s t ffi) h e) = es.mapM (evalBStateHOLFinite s) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons, List.mapM]
      trace_state
      sorry

end Flapjack
