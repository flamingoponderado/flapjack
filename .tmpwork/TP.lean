import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

theorem evalBStateHOLFinite_classical {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [h : DecidablePred state.memaddrs]
    (expression : ExpHOL width) :
    evalBStateHOLFinite state expression =
      @evalBStateHOLFinite width _ state
        (fun a => Classical.propDecidable (state.memaddrs a)) expression := by
  simp only [evalBStateHOLFinite_eq_toExact]
  congr 1

theorem evalBStateHOLFinite_fn_classical {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [h : DecidablePred state.memaddrs] :
    (evalBStateHOLFinite (width := width) state) =
      (fun expression => @evalBStateHOLFinite width _ state
        (fun a => Classical.propDecidable (state.memaddrs a)) expression) := by
  funext expression
  simp only [evalBStateHOLFinite_eq_toExact]
  congr 1

theorem holIteClassical {α : Type} (c : Prop) [h : Decidable c] (a b : α) :
    @ite α c h a b = @ite α c (Classical.propDecidable c) a b := by
  rw [Subsingleton.elim h (Classical.propDecidable c)]

set_option maxHeartbeats 800000 in
example {width : Nat} [NeZero width] {β : Type}
    (name : MlS) (operation : PrimOp) (arguments : List (ExpHOL width))
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.primitive name operation arguments) state =
      ret (.inr (match arguments.mapM (evalBStateHOLFinite state) with
      | none => (some .error, state)
      | some values =>
          match panPrimopHOLExact operation values with
          | none => (some .error, state)
          | some value =>
              if isValidValueBState state .local name value then
                (none, setVarBState name value state)
              else (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.primitive name operation arguments, state) =
      hProgPrimitive name operation arguments state from rfl]
  rw [hProgPrimitive]
  rw [evalBStateHOLFinite_fn_classical]
  simp only [holIteClassical]
  trace_state

end Flapjack
