import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

set_option maxHeartbeats 800000 in
example {width : Nat} [NeZero width] {β : Type}
    (kind : VarKind) (name : MlS) (value : ExpHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.assign kind name value) state =
      (match evalBStateHOLFinite state value with
      | none => ret (.inr (some .error, state))
      | some value' =>
          ret (.inr (if isValidValueBState state kind name value' then
              (none, setKvarBState kind name value' state)
            else (some .error, state)))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.assign kind name value, state) =
      hProgAssign kind name value state from rfl]
  rw [hProgAssign]
  set_option pp.all true in
  trace_state
  cases h : evalBStateHOLFinite state value with
  | none => simp only [h, holMrec_simps_ret]
  | some value' =>
      cases h2 : isValidValueBState state kind name value' with
      | true => simp only [h, h2, holMrec_simps_ret]
      | false => simp only [h, h2, holMrec_simps_ret]

end Flapjack
