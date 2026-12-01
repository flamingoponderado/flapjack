import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

set_option maxHeartbeats 1600000 in
example {width : Nat} [NeZero width] {β : Type}
    (guard : ExpHOL width) (body : ProgHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.while guard body) state =
      (match evalBStateHOLFinite state guard with
      | some (.val (.word (0 : BitVec width))) => ret (.inr (none, state))
      | some (.val (.word _)) =>
          tau (holBind (hProgMrec (β := β) body state) (fun answer =>
            match answer with
            | .inl _ => ret (.inr (some .error, state))
            | .inr (result, state') =>
                match result with
                | none => tau (hProgMrec (β := β) (ProgHOL.while guard body) state')
                | some .break => ret (.inr (none, state'))
                | some .continue =>
                    tau (hProgMrec (β := β) (ProgHOL.while guard body) state')
                | _ => ret (.inr (result, state'))))
      | _ => ret (.inr (some .error, state))) := by
  simp only [hProgMrec, hProg, hProgWhile]
  rw [holIter_thm]
  trace_state

end Flapjack
