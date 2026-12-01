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

set_option maxHeartbeats 800000 in
example {width : Nat} [NeZero width] {β : Type}
    (destination source : ExpHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.store destination source) state =
      ret (.inr (match evalBStateHOLFinite state destination, evalBStateHOLFinite state source with
      | none, _ => (some .error, state)
      | some (.val (.word address)), none => (some .error, state)
      | some (.val (.word address)), some value =>
          match panMemStoresHOL address (flattenHOL value) state.memaddrs state.memory with
          | none => (some .error, state)
          | some memory => (none, { state with memory := memory })
      | _, _ => (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.store destination source, state) =
      hProgStore destination source state from rfl]
  rw [hProgStore]
  simp only [evalBStateHOLFinite_classical]
  repeat' (first | split | simp_all)
