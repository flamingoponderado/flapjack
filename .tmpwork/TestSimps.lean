import Flapjack.Pancake.Semantics.PanItree.Theorems
open Flapjack
open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
namespace Flapjack
open PanSemStateFiniteExact

theorem testSimps {width : Nat} [NeZero width] :
    (∀ (β γ δ ε ζ : Type) (tag text : MlS)
        (state : PanBStateFiniteExact width),
        (hProgMrec (β := β) ProgHOL.skip state = ret (.inr (none, state))) ∧
        (hProgMrec (β := γ) ProgHOL.break state =
          ret (.inr (some .break, state))) ∧
        (hProgMrec (β := δ) ProgHOL.tick state = ret (.inr (none, state))) ∧
        (hProgMrec (β := ε) (ProgHOL.annot tag text) state =
          ret (.inr (none, state))) ∧
        (hProgMrec (β := ζ) ProgHOL.continue state =
          ret (.inr (some .continue, state)))) ∧
    (∀ (β : Type) (expression : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.return expression) state =
          ret (.inr (match evalBStateHOLFinite state expression with
          | none => (some .error, state)
          | some value =>
              if sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
              then (some (.returned value), emptyLocalsBState state)
              else (some .error, state)))) ∧
    (∀ (β : Type) (exceptionId : MlS) (expression : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.raise exceptionId expression) state =
          ret (.inr (match (state.eshapes.lookup exceptionId,
              evalBStateHOLFinite state expression) with
          | (some shape, some value) =>
              if shapeEqHOL (shapeOfHOLExact value) shape ∧
                  sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
              then (some (.exception exceptionId value), emptyLocalsBState state)
              else (some .error, state)
          | _ => (some .error, state)))) ∧
    (∀ (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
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
              else ret (.inr (some .error, state)))) ∧
    (∀ (β : Type) (kind : VarKind) (name : MlS) (value : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.assign kind name value) state =
          (match evalBStateHOLFinite state value with
          | none => ret (.inr (some .error, state))
          | some value' =>
              ret (.inr (if isValidValueBState state kind name value' then
                  (none, setKvarBState kind name value' state)
                else (some .error, state))))) ∧
    (∀ (β : Type) (name : MlS) (operation : PrimOp)
        (arguments : List (ExpHOL width))
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.primitive name operation arguments) state =
          ret (.inr (match arguments.mapM (evalBStateHOLFinite state) with
          | none => (some .error, state)
          | some values =>
              match panPrimopHOLExact operation values with
              | none => (some .error, state)
              | some value =>
                  if isValidValueBState state .local name value then
                    (none, setVarBState name value state)
                  else (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.store destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some value) =>
              match panMemStoresHOL address (flattenHOL value) state.memaddrs
                  state.memory with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.store32 destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some (.val (.word value))) =>
              match panMemStore32HOL state.memory state.memaddrs state.be address
                  (BitVec.ofNat 32 value.toNat) with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.val _), _) => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.storeByte destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some (.val (.word value))) =>
              match panMemStoreByteWord8HOL state.memory state.memaddrs state.be
                  address (BitVec.ofNat 8 value.toNat) with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.val _), _) => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) := by
  sorry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β γ δ ε ζ tag text state
    exact holMrecProgTriv tag text state
  · intro β expression state inst
    exact holMrecReturn expression state
  · intro β exceptionId expression state inst
    exact holMrecRaise exceptionId expression state
  · intro name shape initializer body state inst
    exact holMrecDec name shape initializer body state
  · intro β kind name value state inst
    exact holMrecAssign kind name value state
  · intro β name operation arguments state inst
    exact holMrecPrimitive name operation arguments state
  · intro β destination source state inst
    exact holMrecStore destination source state
  · intro β destination source state inst
    exact holMrecStore32 destination source state
  · intro β destination source state inst
    exact holMrecStoreByte destination source state

end Flapjack
