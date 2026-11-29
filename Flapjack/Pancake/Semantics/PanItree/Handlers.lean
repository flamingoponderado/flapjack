module

public import Flapjack.Misc.Itree
public import Flapjack.Pancake.PanLang.Exp
public import Flapjack.Pancake.PanLang.Prog
public import Flapjack.Pancake.Semantics.PanItree.BState
public import Flapjack.Pancake.Semantics.PanSem.DecExact
public import Flapjack.Pancake.Semantics.PanSemStateEval
public import Flapjack.Pancake.PanLang.Decl

@[expose] public section

/-!
# `pan_itreeSem`: the Pancake statement handlers

HOL `pan_itreeSemScript.sml:226-555` turns every Pancake statement into an
itree over the `bstate` carrier: the handlers `h_prog_*` observe the root
`Ret`/`Tau`/`Vis` shape of the interpreter, using `Vis (INL …)` for the
internal (recursive) program steps and `Vis (INR …)` for external events.

This module ports the handlers that are a single `Ret` (no observation
steps): assignment, primop, the three memory stores, raise and return.  They
run `eval` on the exact `bstate`, so each takes the `bstate` carrier and the
`HolItree` result type of the HOL statement, with HOL's word type `α` rendered
as the positive width `width` and the independent result word type `ε` as
`resultWidth` (both `[NeZero …]`, as HOL finite types are nonempty).
`[DecidablePred …]` obligations of the exact evaluator are discharged by
`Classical.propDecidable`, so no premise is added (the same convention as the
reviewed `eval_def` port).

HOL's `Ret (INR …)` returns a *result*, so the result component is
`δ ⊕ (Option (… result) × bstate)` — the internal sum injection `INR` is
`.inr`, `NONE` is `none`, `SOME Error` is `some .error`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)

/-! Canonical finite-map witness for this module's `fmap_as_finite_support`
qualifiers: the `bstate` carrier's four finite-map fields are the canonical
`HolFiniteMapExact` translation of HOL's `|->` fields, invertibly related to
the broad `PanBStateExact` counterpart (re-exported from the owning module
`BState`). -/
namespace PanItreeHandlerWitness

/-- The two `bstate` roundtrips: `toExact`/`ofExact` on the canonical carrier
    and on a finite-support broad state. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] :
    (∀ (state : PanBStateExact width) (h : state.FiniteSupport),
        (PanBStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanBStateFiniteExact width,
        PanBStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanBStateFiniteExact.holFmapAsFiniteSupportWitness

end PanItreeHandlerWitness

/-- HOL `h_prog_assign_def` (`pan_itreeSemScript.sml:254-262`):
    evaluate the source expression, validate the destination through
    `is_valid_value`, and return the kind-specific update or `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_assign_def" 254
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgAssign {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β γ δ : Type} (kind : VarKind) (name : MlS) (expression : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state expression with
  | some value =>
      if isValidValueBState state kind name value then
        ret (.inr (none, setKvarBState kind name value state))
      else ret (.inr (some .error, state))
  | none => ret (.inr (some .error, state))

/-- HOL `h_prog_primitive_def` (`pan_itreeSemScript.sml:264-275`): evaluate
    every argument, run `pan_primop`, validate a local destination, and return
    the update or `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_primitive_def" 264
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgPrimitive {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β γ δ : Type} (name : MlS) (operation : PrimOp) (arguments : List (ExpHOL width))
    (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match arguments.mapM (evalBStateHOLFinite state) with
  | some values =>
      match panPrimopHOLExact operation values with
      | some value =>
          if isValidValueBState state .local name value then
            ret (.inr (none, setVarBState name value state))
          else ret (.inr (some .error, state))
      | none => ret (.inr (some .error, state))
  | none => ret (.inr (some .error, state))

/-- HOL `h_prog_store_def` (`pan_itreeSemScript.sml:277-285`): evaluate both
    expressions, store the flattened source value at the destination word
    address, and return the memory-only update or `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_store_def" 277
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgStore {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β γ δ : Type} (destination source : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state destination, evalBStateHOLFinite state source with
  | some (.val (.word address)), some value =>
      match panMemStoresHOL address (flattenHOL value) state.memaddrs state.memory with
      | some memory => ret (.inr (none, { state with memory := memory }))
      | none => ret (.inr (some .error, state))
  | _, _ => ret (.inr (some .error, state))

/-- HOL `h_prog_store_byte_def` (`pan_itreeSemScript.sml:287-295`): as
    `h_prog_store`, but a single byte store of the low 8 bits (`w2w`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_store_byte_def" 287
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgStoreByte {width resultWidth : Nat} [NeZero width]
    [NeZero resultWidth] {β γ δ : Type} (destination source : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state destination, evalBStateHOLFinite state source with
  | some (.val (.word address)), some (.val (.word value)) =>
      match panMemStoreByteWord8HOL state.memory state.memaddrs state.be address
          (BitVec.ofNat 8 value.toNat) with
      | some memory => ret (.inr (none, { state with memory := memory }))
      | none => ret (.inr (some .error, state))
  | _, _ => ret (.inr (some .error, state))

/-- HOL `h_prog_store_32_def` (`pan_itreeSemScript.sml:297-305`): as
    `h_prog_store`, but a 32-bit store of the low 32 bits (`w2w`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_store_32_def" 297
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgStore32 {width resultWidth : Nat} [NeZero width]
    [NeZero resultWidth] {β γ δ : Type} (destination source : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state destination, evalBStateHOLFinite state source with
  | some (.val (.word address)), some (.val (.word value)) =>
      match panMemStore32HOL state.memory state.memaddrs state.be address
          (BitVec.ofNat 32 value.toNat) with
      | some memory => ret (.inr (none, { state with memory := memory }))
      | none => ret (.inr (some .error, state))
  | _, _ => ret (.inr (some .error, state))

/-- HOL `h_prog_raise_def` (`pan_itreeSemScript.sml:445-454`): look up the
    exception shape and evaluate the expression; a matching, small enough
    value becomes `SOME (Exception eid value)` with emptied locals. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_raise_def" 445
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgRaise {width : Nat} [NeZero width] {β γ δ : Type}
    (exceptionId : MlS) (expression : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match state.eshapes.lookup exceptionId, evalBStateHOLFinite state expression with
  | some shape, some value =>
      if shapeEqHOL (shapeOfHOLExact value) shape ∧
          sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32 then
        ret (.inr (some (.exception exceptionId value), emptyLocalsBState state))
      else ret (.inr (some .error, state))
  | _, _ => ret (.inr (some .error, state))

/-- HOL `h_prog_return_def` (`pan_itreeSemScript.sml:456-464`): evaluate the
    expression; a small enough value becomes `SOME (Return value)` with emptied
    locals. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_return_def" 456
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgReturn {width : Nat} [NeZero width] {β γ δ : Type}
    (expression : ExpHOL width) (state : PanBStateFiniteExact width) :
    HolItree β γ
      (δ ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state expression with
  | some value =>
      if sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32 then
        ret (.inr (some (.returned value), emptyLocalsBState state))
      else ret (.inr (some .error, state))
  | none => ret (.inr (some .error, state))

/-! ### Observation steps: declarations, sequencing, conditionals, loops

These handlers observe the internal program steps through `Vis (INL …)` and
answer them through the continuation, exactly as HOL does.  Their answer type
is `β ⊕ (Option (γ result) × bstate)`, their events `(δ × bstate) ⊕ ε`, and
their result `ζ ⊕ (Option (γ result) × bstate)` (HOL's `β + γ result option #
α bstate`, `δ # α bstate + ε` and `ζ + γ result option # α bstate`). -/

/-- HOL `h_prog_dec_def` (`pan_itreeSemScript.sml:226-238`): evaluate the
    initializer, check the declared shape, then hand the body to the caller as
    an internal step and restore the previous binding of the name afterwards
    (`res_var`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_dec_def" 226
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgDec {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β δ ε ζ : Type} (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
    (body : δ) (state : PanBStateFiniteExact width) :
    HolItree (β ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width))
      ((δ × PanBStateFiniteExact width) ⊕ ε)
      (ζ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state initializer with
  | some value =>
      if shapeEqHOL shape (shapeOfHOLExact value) then
        vis (.inl (body, setVarBState name value state))
          (fun answer =>
            ret (.inr (match answer with
              | .inl _ => (some .error, state)
              | .inr (result, state') =>
                  (result, { state' with
                    locals := PanSemStateFiniteExact.resVarHOLFinite state'.locals
                      (name, state.locals.lookup name) }))))
      else ret (.inr (some .error, state))
  | none => ret (.inr (some .error, state))

/-- HOL `h_prog_seq_def` (`pan_itreeSemScript.sml:240-252`): run the first
    program as an internal step; when it reports `NONE`, run the second one on
    the updated state, otherwise return the first result unchanged. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_seq_def" 240
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgSeq {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β δ ε ζ : Type} (first second : δ) (state : PanBStateFiniteExact width) :
    HolItree (β ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width))
      ((δ × PanBStateFiniteExact width) ⊕ ε)
      (ζ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  vis (.inl (first, state))
    (fun answer =>
      match answer with
      | .inl _ => ret (.inr (some .error, state))
      | .inr (result, state') =>
          match result with
          | none =>
              vis (.inl (second, state'))
                (fun answer =>
                  ret (.inr (match answer with
                    | .inl _ => (some .error, state)
                    | .inr (result, state'') => (result, state''))))
          | some _ => ret (.inr (result, state')))

/-- HOL `h_prog_cond_def` (`pan_itreeSemScript.sml:307-316`): evaluate the
    guard; a nonzero word selects the first program, everything else is an
    `Error` with the original state. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_cond_def" 307
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgCond {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β δ ε ζ : Type} (guard : ExpHOL width) (thenProgram elseProgram : δ)
    (state : PanBStateFiniteExact width) :
    HolItree (β ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width))
      ((δ × PanBStateFiniteExact width) ⊕ ε)
      (ζ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state guard with
  | some (.val (.word value)) =>
      vis (.inl (if value ≠ 0 then thenProgram else elseProgram, state))
        (fun answer =>
          ret (.inr (match answer with
            | .inl _ => (some .error, state)
            | .inr (result, state') => (result, state'))))
  | _ => ret (.inr (some .error, state))

/-- HOL `h_prog_while_def` (`pan_itreeSemScript.sml:318-336`): the loop is an
    `itree_iter` over `(program, state)`; a nonzero guard emits the body as an
    internal step and `NONE`/`Continue` answers iterate while `Break` finishes
    with `NONE` and every other result propagates. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_while_def" 318
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgWhile {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β δ ε ζ : Type} (guard : ExpHOL width) (body : δ)
    (state : PanBStateFiniteExact width) :
    HolItree (β ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width))
      ((δ × PanBStateFiniteExact width) ⊕ ε)
      (ζ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  holIter (fun seed : δ × PanBStateFiniteExact width =>
    match evalBStateHOLFinite seed.2 guard with
    | some (.val (.word value)) =>
        if value ≠ 0 then
          vis (.inl (seed.1, seed.2))
            (fun answer =>
              ret (match answer with
                | .inl _ => .inr (.inr (some .error, seed.2))
                | .inr (result, state') =>
                    match result with
                    | some .break => .inr (.inr (none, state'))
                    | some .continue => .inl (seed.1, state')
                    | none => .inl (seed.1, state')
                    | _ => .inr (.inr (result, state'))))
        else ret (.inr (.inr (none, seed.2)))
    | _ => ret (.inr (.inr (some .error, seed.2)))) (body, state)

/-! ### Calls: the call continuations and the call statements

HOL's `h_handle_call_ret` / `h_handle_deccall_ret` are the continuations of
the `Vis (INL (callee_prog, …))` call steps: they consume the callee's answer
(`ζ ⊕ (Option (α result) × bstate)`) and produce the caller's result
(`ε ⊕ (Option (α result) × bstate)`).  Their event type is
`(γ × bstate) ⊕ δ`, where `γ` is the callee-program type variable exactly as
the typed captures print it. -/

/-- HOL `h_handle_call_ret_def` (`pan_itreeSemScript.sml:340-375`): every
    non-`Return`/`Exception` answer is an `Error`; a `Return` checks the shape
    and either propagates the return value (no call type), keeps the caller
    locals, or stores into the declared result variable; an `Exception` either
    propagates it (no handler) or, for a matching identifier, runs the handler
    program on the exception value. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_handle_call_ret_def" 340
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hHandleCallRet {width : Nat} [NeZero width] {β γ δ ε ζ : Type}
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × γ)))
    (resultShape : ShapeHOL) (state : PanBStateFiniteExact width)
    (answer : ζ ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :
    HolItree (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      ((γ × PanBStateFiniteExact width) ⊕ δ)
      (ε ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match answer with
  | .inl _ => ret (.inr (some .error, state))
  | .inr (none, state') => ret (.inr (some .error, state'))
  | .inr (some .break, state') => ret (.inr (some .error, state'))
  | .inr (some .continue, state') => ret (.inr (some .error, state'))
  | .inr (some (.returned returnValue), state') =>
      if shapeEqHOL (shapeOfHOLExact returnValue) resultShape then
        match callType with
        | none => ret (.inr (some (.returned returnValue), emptyLocalsBState state'))
        | some (none, _) => ret (.inr (none, { state' with locals := state.locals }))
        | some (some (kind, name), _) =>
            if isValidValueBState state kind name returnValue then
              ret (.inr (none, setKvarBState kind name returnValue
                { state' with locals := state.locals }))
            else ret (.inr (some .error, state'))
      else ret (.inr (some .error, state'))
  | .inr (some (.exception exceptionId exceptionValue), state') =>
      match callType with
      | none => ret (.inr (some (.exception exceptionId exceptionValue),
          emptyLocalsBState state'))
      | some (_, none) => ret (.inr (some (.exception exceptionId exceptionValue),
          emptyLocalsBState state'))
      | some (_, some (handlerId, handlerVariable, handlerProgram)) =>
          if exceptionId = handlerId then
            match state.eshapes.lookup exceptionId with
            | some shape =>
                if shapeEqHOL (shapeOfHOLExact exceptionValue) shape ∧
                    isValidValueBState state .local handlerVariable exceptionValue then
                  vis (.inl (handlerProgram, setVarBState handlerVariable exceptionValue
                      { state' with locals := state.locals }))
                    (fun answer =>
                      ret (.inr (match answer with
                        | .inl _ => (some .error, state')
                        | .inr (result, state'') => (result, state''))))
                else ret (.inr (some .error, state'))
            | none => ret (.inr (some .error, state'))
          else ret (.inr (some (.exception exceptionId exceptionValue),
            emptyLocalsBState state'))
  | .inr (result, state') => ret (.inr (result, emptyLocalsBState state'))

/-- HOL `h_prog_call_def` (`pan_itreeSemScript.sml:377-386`): evaluate the
    arguments, look up the callee code, and hand the callee program with its
    new locals to the caller as an internal step, answering through
    `h_handle_call_ret`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_call_def" 377
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgCall {width : Nat} [NeZero width] {β γ δ : Type}
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (functionName : MlS) (arguments : List (ExpHOL width))
    (state : PanBStateFiniteExact width) :
    HolItree (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      ((ProgHOL width × PanBStateFiniteExact width) ⊕ γ)
      (δ ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match arguments.mapM (evalBStateHOLFinite state) with
  | some values =>
      match PanSemStateFiniteExact.lookupCodeCanonicalHOL state.code functionName values with
      | some (calleeProgram, newLocals, resultShape) =>
          vis (.inl (calleeProgram, { state with locals := newLocals }))
            (hHandleCallRet callType resultShape state)
      | none => ret (.inr (some .error, state))
  | none => ret (.inr (some .error, state))

/-- HOL `h_handle_deccall_ret_def` (`pan_itreeSemScript.sml:388-402`): as
    `h_handle_call_ret`, but a `Return` whose value matches both the declared
    and the callee shape runs the continuation program with the result stored
    in `rt` and restores the caller binding of `rt` afterwards. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_handle_deccall_ret_def" 388
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hHandleDecCallRet {width : Nat} [NeZero width] {β γ δ ε ζ : Type}
    (resultVariable : MlS) (shape : ShapeHOL) (continuation : γ)
    (resultShape : ShapeHOL) (state : PanBStateFiniteExact width)
    (answer : ζ ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :
    HolItree (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      ((γ × PanBStateFiniteExact width) ⊕ δ)
      (ε ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match answer with
  | .inl _ => ret (.inr (some .error, state))
  | .inr (none, state') => ret (.inr (some .error, state'))
  | .inr (some .break, state') => ret (.inr (some .error, state'))
  | .inr (some .continue, state') => ret (.inr (some .error, state'))
  | .inr (some (.returned returnValue), state') =>
      if shapeEqHOL (shapeOfHOLExact returnValue) shape ∧
          shapeEqHOL (shapeOfHOLExact returnValue) resultShape then
        vis (.inl (continuation, setVarBState resultVariable returnValue
            { state' with locals := state.locals }))
          (fun answer =>
            ret (.inr (match answer with
              | .inl _ => (some .error, state')
              | .inr (result, state'') =>
                  (result, { state'' with
                    locals := PanSemStateFiniteExact.resVarHOLFinite state''.locals
                      (resultVariable, state.locals.lookup resultVariable) }))))
      else ret (.inr (some .error, state'))
  | .inr (result, state') => ret (.inr (result, emptyLocalsBState state'))

/-- HOL `h_prog_deccall_def` (`pan_itreeSemScript.sml:404-413`): evaluate the
    arguments, look up the callee, and run the callee program as an internal
    step, answering through `h_handle_deccall_ret` with the continuation
    program. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_deccall_def" 404
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgDecCall {width : Nat} [NeZero width] {β γ δ : Type}
    (resultVariable : MlS) (shape : ShapeHOL) (functionName : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      ((ProgHOL width × PanBStateFiniteExact width) ⊕ γ)
      (δ ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match arguments.mapM (evalBStateHOLFinite state) with
  | some values =>
      match PanSemStateFiniteExact.lookupCodeCanonicalHOL state.code functionName values with
      | some (calleeProgram, newLocals, resultShape) =>
          vis (.inl (calleeProgram, { state with locals := newLocals }))
            (hHandleDecCallRet resultVariable shape continuation resultShape state)
      | none => ret (.inr (some .error, state))
  | none => ret (.inr (some .error, state))

/-- HOL `h_prog_ext_call_def` (`pan_itreeSemScript.sml:415-443`): evaluate the
    four expressions, read the configuration and array byte arrays, and emit
    the FFI call `(ExtCall name, conf_bytes, array_bytes)` as an external event
    (`Vis (INR …)`); the answer is either the outcome (final event with emptied
    locals) or the returned bytes (written back into memory when the length is
    unchanged), and HOL's empty-name case writes the array bytes directly. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_ext_call_def" 415
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgExtCall {width resultWidth : Nat} [NeZero width] [NeZero resultWidth]
    {β γ δ : Type} (functionName : MlS) (configurationPtr configurationLength
    arrayPointer arrayLength : ExpHOL width) (state : PanBStateFiniteExact width) :
    HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕ β)
      (γ ⊕ (HolFfiName × List (BitVec 8) × List (BitVec 8)))
      (δ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state configurationPtr,
      evalBStateHOLFinite state configurationLength,
      evalBStateHOLFinite state arrayPointer,
      evalBStateHOLFinite state arrayLength with
  | some (.val (.word configurationAddress)), some (.val (.word configurationSize)),
    some (.val (.word arrayAddress)), some (.val (.word arraySize)) =>
      match readBytearrayWordHOL (byteWidth := 8) configurationAddress configurationSize.toNat
              (panMemLoadByteWord8HOL state.memory state.memaddrs state.be),
            readBytearrayWordHOL (byteWidth := 8) arrayAddress arraySize.toNat
              (panMemLoadByteWord8HOL state.memory state.memaddrs state.be) with
      | some configurationBytes, some arrayBytes =>
          if functionName.explode ≠ [] then
            vis (.inr (HolFfiName.extCall functionName, configurationBytes, arrayBytes))
              (fun answer =>
                ret (.inr (match answer with
                  | .inl (.inl outcome) =>
                      (some (.finalFfi (HolFinalEvent.mk (HolFfiName.extCall functionName)
                            configurationBytes arrayBytes outcome)), emptyLocalsBState state)
                  | .inl (.inr newBytes) =>
                      if newBytes.length = arrayBytes.length then
                        let nextMemory := panWriteBytearrayWord8HOL arrayAddress newBytes
                          state.memory state.memaddrs state.be
                        (none, { state with memory := nextMemory })
                      else
                        let failedEvent := HolFinalEvent.mk (HolFfiName.extCall functionName)
                          configurationBytes arrayBytes HolFfiOutcome.failed
                        (some (.finalFfi failedEvent), emptyLocalsBState state)
                  | .inr _ => (some .error, state))))
          else
            let nextMemory := panWriteBytearrayWord8HOL arrayAddress arrayBytes
              state.memory state.memaddrs state.be
            ret (.inr (none, { state with memory := nextMemory }))
      | _, _ => ret (.inr (some .error, state))
  | _, _, _, _ => ret (.inr (some .error, state))

end Flapjack
