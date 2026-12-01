import Flapjack.Pancake.Semantics.PanItree.Handlers

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)

example {width : Nat} [NeZero width] (kind : VarKind) (name : MlS)
    (value : ExpHOL width) (state : PanBStateFiniteExact width) :
    hProgAssign (width := width) (resultWidth := width) (β := HolFfiOutcome ⊕ List (BitVec 8))
      (γ := HolFfiName × List (BitVec 8) × List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
      kind name value state =
    (match @evalBStateHOLFinite width _ state
        (fun a => Classical.propDecidable (state.memaddrs a)) value with
      | none => ret (.inr (some .error, state))
      | some value' =>
          ret (.inr (if isValidValueBState state kind name value' then
              (none, setKvarBState kind name value' state)
            else (some .error, state)))) := by
  rw [hProgAssign]

end Flapjack
