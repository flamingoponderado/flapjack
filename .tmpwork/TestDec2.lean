import Flapjack.Pancake.Semantics.PanItree.Ltree
open Flapjack
open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.PanSemStateFiniteExact
namespace Flapjack

example {width : Nat} [NeZero width] :
    (True ∧
    ∀ (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
        (body : ProgHOL width) (state : PanBStateFiniteExact width)
        [DecidablePred state.memaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.dec name shape initializer body) state =
          match evalBStateHOLFinite state initializer with
          | none => ret (.inr (some .error, state))
          | some value =>
              if shapeEqHOL (shapeOfHOLExact value) shape then
                tau (holBind
                  (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    body (setVarBState name value state))
                  (fun a =>
                    ret (.inr (match a with
                      | .inl _ => (some .error, state)
                      | .inr (result, state') =>
                          (result, { state' with
                            locals := resVarHOLFinite state'.locals
                              (name, state.locals.lookup name) })))))
              else ret (.inr (some .error, state))) := by
  refine ⟨trivial, ?_⟩
  intro name shape initializer body state inst
  exact holMrecDec name shape initializer body state

end Flapjack
