module

public import Flapjack.Misc.Itree
public import Flapjack.Byte
public import Flapjack.Byte.WordOfBytes
public import Flapjack.Pancake.PanLang.Exp
public import Flapjack.Pancake.PanLang.Prog
public import Flapjack.Pancake.Semantics.PanItree.BState
public import Flapjack.Pancake.Semantics.PanItree.Sem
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

/-- The answer/payload type of HOL's `ptree` abbreviation
    (`pan_itreeSemScript.sml:607`):
    `(ffi_outcome + word8 list) + α result option # α bstate`. -/
abbrev PanItreePayload (width : Nat) [NeZero width] :=
  (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
    (Option (PanSemResultExact width) × PanBStateFiniteExact width)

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

/-- Canonical `PanSemStateFiniteExact` roundtrip, re-exported for the
    cross-carrier `fmap_as_finite_support_relation` qualifier on `ext_access`. -/
theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

/-- Canonical `PanBStateFiniteExact` roundtrip, re-exported for the
    cross-carrier `fmap_as_finite_support_relation` qualifier on `bst_access`. -/
theorem holFmapAsFiniteSupportRelationWitness_PanBStateFiniteExact
    {width : Nat} [NeZero width] :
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

/-! ### Shared-memory handlers

HOL's shared-memory statements emit `SharedMem MappedRead`/`MappedWrite`
events whose payload is the `ev` triple `(ffiname, n2w nb :: [], bytes)`.  The
typed captures generalise the `n2w nb` word to an independent word type
(`δ word`/`ε word`), so the middle list is width-indexed by its own
`eventWidth`; the returned bytes are the FFI answer (`ffi_outcome + word8
list` for loads, a bare `β list` for stores, whose element type is never
inspected). -/

/-- HOL `h_prog_sh_mem_load_def` (`pan_itreeSemScript.sml:466-511`): evaluate
    the address, require a word-valued destination variable, and emit a
    `MappedRead` request for `word_to_bytes addr F`; the answer is either the
    outcome (final event, emptied locals) or the returned bytes (written into
    the destination word when the length matches).  A zero `nb_op` tests the
    plain address, otherwise the byte-aligned one. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_sh_mem_load_def" 466
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgShMemLoad {width : Nat} [NeZero width] {eventWidth : Nat}
    [NeZero eventWidth] {resultWidth : Nat} [NeZero resultWidth]
    {β γ ε : Type} (operation : OpSize) (kind : VarKind) (name : MlS)
    (address : ExpHOL width) (state : PanBStateFiniteExact width) :
    HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕ β)
      (γ ⊕ (HolFfiName × List (BitVec eventWidth) × List (BitVec 8)))
      (ε ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state address with
  | some (.val (.word wordAddress)) =>
      match lookupKvarBState kind name state with
      | some (.val _) =>
          let byteCount := nbOpHOL operation
          let sizeBytes := [BitVec.ofNat eventWidth byteCount]
          let finalSizeBytes := [BitVec.ofNat 8 byteCount]
          let bytes := HolByte.wordToBytes wordAddress false
          let answerHandler (answer : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕ β) :
              HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕ β)
                (γ ⊕ (HolFfiName × List (BitVec eventWidth) × List (BitVec 8)))
                (ε ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
            ret (.inr (match answer with
              | .inl (.inl outcome) =>
                  (some (.finalFfi (HolFinalEvent.mk
                    (HolFfiName.sharedMem HolShmemOp.mappedRead) finalSizeBytes bytes outcome)),
                    emptyLocalsBState state)
              | .inl (.inr newBytes) =>
                  if newBytes.length = bytes.length then
                    (none, setKvarBState kind name
                      (.val (.word (HolByte.wordOfBytes false 0 newBytes))) state)
                  else
                    let failedEvent := HolFinalEvent.mk
                      (HolFfiName.sharedMem HolShmemOp.mappedRead) finalSizeBytes bytes
                      HolFfiOutcome.failed
                    (some (.finalFfi failedEvent), emptyLocalsBState state)
              | .inr _ => (some .error, state)))
          if byteCount = 0 then
            if state.shMemaddrs wordAddress then
              vis (.inr (HolFfiName.sharedMem HolShmemOp.mappedRead, sizeBytes, bytes))
                answerHandler
            else ret (.inr (some .error, state))
          else
            if state.shMemaddrs (panByteAlignHOL wordAddress) then
              vis (.inr (HolFfiName.sharedMem HolShmemOp.mappedRead, sizeBytes, bytes))
                answerHandler
            else ret (.inr (some .error, state))
      | _ => ret (.inr (some .error, state))
  | _ => ret (.inr (some .error, state))

/-- HOL `h_prog_sh_mem_store_def` (`pan_itreeSemScript.sml:513-553`): evaluate
    address and value, require two words, and emit a `MappedWrite` request whose
    bytes are `word_to_bytes w F ++ word_to_bytes addr F` for a zero `nb_op` and
    `TAKE nb (word_to_bytes w F) ++ word_to_bytes addr F` otherwise (aligned
    address); the answer only checks the returned length and leaves the state
    unchanged. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_sh_mem_store_def" 513
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgShMemStore {width : Nat} [NeZero width] {eventWidth : Nat}
    [NeZero eventWidth] {resultWidth : Nat} [NeZero resultWidth]
    {β γ δ ζ : Type} (operation : OpSize) (address value : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    HolItree ((HolFfiOutcome ⊕ List β) ⊕ γ)
      (δ ⊕ (HolFfiName × List (BitVec eventWidth) × List (BitVec 8)))
      (ζ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
  letI := Classical.propDecidable
  match evalBStateHOLFinite state address, evalBStateHOLFinite state value with
  | some (.val (.word wordAddress)), some (.val (.word wordValue)) =>
      let byteCount := nbOpHOL operation
      let sizeBytes := [BitVec.ofNat eventWidth byteCount]
      let finalSizeBytes := [BitVec.ofNat 8 byteCount]
      let addressBytes := HolByte.wordToBytes wordAddress false
      let answerHandler (bytes : List (BitVec 8))
          (answer : (HolFfiOutcome ⊕ List β) ⊕ γ) :
          HolItree ((HolFfiOutcome ⊕ List β) ⊕ γ)
            (δ ⊕ (HolFfiName × List (BitVec eventWidth) × List (BitVec 8)))
            (ζ ⊕ (Option (PanSemResultExact resultWidth) × PanBStateFiniteExact width)) :=
          ret (.inr (match answer with
            | .inl (.inl outcome) =>
                (some (.finalFfi (HolFinalEvent.mk
                  (HolFfiName.sharedMem HolShmemOp.mappedWrite) finalSizeBytes bytes outcome)),
                  state)
            | .inl (.inr newBytes) =>
                if newBytes.length = bytes.length then (none, state)
                else
                  let failedEvent := HolFinalEvent.mk
                    (HolFfiName.sharedMem HolShmemOp.mappedWrite) finalSizeBytes bytes
                    HolFfiOutcome.failed
                  (some (.finalFfi failedEvent), state)
            | .inr _ => (some .error, state)))
      if byteCount = 0 then
        let bytes := HolByte.wordToBytes wordValue false ++ addressBytes
        if state.shMemaddrs wordAddress then
          vis (.inr (HolFfiName.sharedMem HolShmemOp.mappedWrite, sizeBytes, bytes))
            (answerHandler bytes)
        else ret (.inr (some .error, state))
      else
        let bytes := (HolByte.wordToBytes wordValue false).take byteCount ++ addressBytes
        if state.shMemaddrs (panByteAlignHOL wordAddress) then
          vis (.inr (HolFfiName.sharedMem HolShmemOp.mappedWrite, sizeBytes, bytes))
            (answerHandler bytes)
        else ret (.inr (some .error, state))
  | _, _ => ret (.inr (some .error, state))

/-! ### The interpreter and the top-level evaluator

HOL's `h_prog` dispatches on the program constructor and hands the statement to
its handler; `mrec_sem` is HOL's `Overload mrec_sem = λp s. mrec h_prog
(h_prog (p,s))`; `itree_evaluate` unfolds the `mrec` tree, mapping the answer
`INL (ffi_outcome + word8 list)` to `(SOME Error, s)` and keeping the internal
`INR (result, state)` answers, so the resulting itree answers FFI events with
`ffi_outcome + word8 list` and returns `α result option # α bstate`. -/

/-- HOL `h_prog_def` (`pan_itreeSemScript.sml:555-577`): the interpreter, one
    clause per `prog` constructor in HOL's order. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_def" 555
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProg {width : Nat} [NeZero width] {β : Type}
    (step : ProgHOL width × PanBStateFiniteExact width) :
    HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      ((ProgHOL width × PanBStateFiniteExact width) ⊕
        (HolFfiName × List (BitVec 8) × List (BitVec 8)))
      (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  match step.1 with
  | .skip => ret (.inr (none, step.2))
  | .annot _ _ => ret (.inr (none, step.2))
  | .dec name shape initializer body => hProgDec name shape initializer body step.2
  | .assign kind name expression => hProgAssign kind name expression step.2
  | .primitive name operation arguments => hProgPrimitive name operation arguments step.2
  | .store destination source => hProgStore destination source step.2
  | .store32 destination source => hProgStore32 destination source step.2
  | .storeByte destination source => hProgStoreByte destination source step.2
  | .shMemLoad operation kind name address =>
      hProgShMemLoad operation kind name address step.2
  | .shMemStore operation address expression =>
      hProgShMemStore operation address expression step.2
  | .seq first second => hProgSeq first second step.2
  | .ite guard thenBranch elseBranch => hProgCond guard thenBranch elseBranch step.2
  | .while guard body => hProgWhile guard body step.2
  | .break => ret (.inr (some .break, step.2))
  | .continue => ret (.inr (some .continue, step.2))
  | .call callType target arguments => hProgCall callType target arguments step.2
  | .decCall resultVariable shape target arguments continuation =>
      hProgDecCall resultVariable shape target arguments continuation step.2
  | .extCall functionName configurationPtr configurationLength arrayPtr arrayLength =>
      hProgExtCall functionName configurationPtr configurationLength arrayPtr arrayLength
        step.2
  | .raise exceptionId expression => hProgRaise exceptionId expression step.2
  | .return expression => hProgReturn expression step.2
  | .tick => ret (.inr (none, step.2))

/-- HOL `Overload mrec_sem = λp s. mrec h_prog (h_prog (p,s))`
    (`pan_itreeSemScript.sml:791`): the interpreter's `mrec` tree.  The typed
    capture `mrec_sem_typed` gives `α prog -> α bstate ->
    ((ffi_outcome + word8 list) + α result option # α bstate, ev,
    β + α result option # α bstate) itree`, so the result type keeps an
    independent `β` while the handler instance is at
    `ffi_outcome + word8 list` (HOL instantiates the polymorphic `h_prog`
    twice). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_sem" 791
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgMrec {width : Nat} [NeZero width] {β : Type}
    (program : ProgHOL width) (state : PanBStateFiniteExact width) :
    HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  holMrec
    (fun step : ProgHOL width × PanBStateFiniteExact width =>
      hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) step)
    (hProg (β := β) (program, state))

/-- HOL `itree_evaluate_def` (`pan_itreeSemScript.sml:582-593`): unfold the
    interpreter's `mrec` tree; `Ret` answers are normalised by `g` (internal
    results pass through, FFI answers become `(SOME Error, s)`), `Tau` steps
    stay, and `Vis` events are re-answered with the FFI answer half. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_evaluate_def" 582
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
noncomputable def hProgItreeEvaluate {width : Nat} [NeZero width]
    (program : ProgHOL width) (state : PanBStateFiniteExact width) :
    HolItree (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) :=
  let g : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) :=
    fun answer =>
      match answer with
      | .inr result => result
      | .inl _ => (some .error, state)
  holUnfold (fun tree =>
    match holFirstStep tree with
    | .ret result => .ret (g result)
    | .tau inner => .tau inner
    | .vis event continuation => .vis event (fun answer => continuation (.inl answer)))
    (hProgMrec program state)

/-! ### The `panSem` ↔ `bstate` conversions

`ext` adds HOL's `clock` and `'ffi ffi_state` to a `bstate`, and `bst` drops
them; every other field is copied unchanged.  Both records are the reviewed
exact carriers, so the fields cross without any representation change. -/

/-- HOL `ext_def` (`pan_itreeSemScript.sml:625-631`): the `panSem` state with
    the same fields as the `bstate` plus the given clock and FFI state.

    The declaration copies the four translated `|->` fields between two
    carriers (`PanBStateFiniteExact` and `PanSemStateFiniteExact`) that both
    declare them, so it is recorded with the cross-carrier qualifier. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_def"
  (fmap_as_finite_support_cross_carrier :=
    (src := PanBStateFiniteExact) (dst := PanSemStateFiniteExact)
    (fields := [locals, globals, code, eshapes]))
  (words_as_type_indexed_bitvec)]
def extHOL {width : Nat} {σ : Type} [NeZero width]
    (state : PanBStateFiniteExact width) (clock : Nat) (ffi : HolFfiState σ) :
    PanSemStateFiniteExact width σ :=
  { locals := state.locals
    globals := state.globals
    structs := state.structs
    code := state.code
    eshapes := state.eshapes
    memory := state.memory
    memaddrs := state.memaddrs
    shMemaddrs := state.shMemaddrs
    clock := clock
    be := state.be
    ffi := ffi
    baseAddr := state.baseAddr
    topAddr := state.topAddr }

/-- HOL `bst_def` (`pan_itreeSemScript.sml:692-698`): the `bstate` of a `panSem`
    state, dropping the clock and the FFI state.  Recorded with the same
    cross-carrier qualifier as `extHOL`, with the two carriers swapped. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_def"
  (fmap_as_finite_support_cross_carrier :=
    (src := PanSemStateFiniteExact) (dst := PanBStateFiniteExact)
    (fields := [locals, globals, code, eshapes]))
  (words_as_type_indexed_bitvec)]
def bstHOL {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ) : PanBStateFiniteExact width :=
  { locals := state.locals
    globals := state.globals
    structs := state.structs
    code := state.code
    eshapes := state.eshapes
    memory := state.memory
    memaddrs := state.memaddrs
    shMemaddrs := state.shMemaddrs
    be := state.be
    baseAddr := state.baseAddr
    topAddr := state.topAddr }

/-- The `ext`/`bst` field copy is exact: dropping the clock and FFI state from
    the extended `bstate` returns the original `bstate`. -/
theorem holFmapAsFiniteSupportCrossCarrierWitness_extHOL {width : Nat} {σ : Type}
    [NeZero width] (t : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    (bstHOL (extHOL t k ffi) : PanBStateFiniteExact width) = t ∧
      (extHOL t k ffi : PanSemStateFiniteExact width σ).clock = k := by
  exact ⟨rfl, rfl⟩

/-- The `bst`/`ext` field copy is exact: re-extending the dropped state with its
    own clock and FFI state returns the original `panSem` state. -/
theorem holFmapAsFiniteSupportCrossCarrierWitness_bstHOL {width : Nat} {σ : Type}
    [NeZero width] (s : PanSemStateFiniteExact width σ) :
    (extHOL (bstHOL s) s.clock s.ffi : PanSemStateFiniteExact width σ) = s ∧
      (bstHOL s : PanBStateFiniteExact width).locals = s.locals := by
  exact ⟨rfl, rfl⟩

/-- HOL `ext_access` (`pan_itreeSemScript.sml:643-662`): `ext` keeps every
    `bstate` field and installs the given FFI state and clock. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_access" 643
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holExtAccess {width : Nat} {σ : Type} [NeZero width]
    (t : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    ((extHOL t k ffi : PanSemStateFiniteExact width σ)).locals = t.locals ∧
    (extHOL t k ffi).globals = t.globals ∧
    (extHOL t k ffi).structs = t.structs ∧
    (extHOL t k ffi).code = t.code ∧
    (extHOL t k ffi).eshapes = t.eshapes ∧
    (extHOL t k ffi).memory = t.memory ∧
    (extHOL t k ffi).memaddrs = t.memaddrs ∧
    (extHOL t k ffi).shMemaddrs = t.shMemaddrs ∧
    (extHOL t k ffi).be = t.be ∧
    (extHOL t k ffi).ffi = ffi ∧
    (extHOL t k ffi).baseAddr = t.baseAddr ∧
    (extHOL t k ffi).topAddr = t.topAddr ∧
    (extHOL t k ffi).clock = k := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `bst_access` (`pan_itreeSemScript.sml:708-725`): `bst` keeps every
    `panSem` state field except the clock and the FFI state. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_access" 708
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holBstAccess {width : Nat} {σ : Type} [NeZero width]
    (t : PanSemStateFiniteExact width σ) :
    ((bstHOL t : PanBStateFiniteExact width)).locals = t.locals ∧
    (bstHOL t).globals = t.globals ∧
    (bstHOL t).structs = t.structs ∧
    (bstHOL t).code = t.code ∧
    (bstHOL t).eshapes = t.eshapes ∧
    (bstHOL t).memory = t.memory ∧
    (bstHOL t).memaddrs = t.memaddrs ∧
    (bstHOL t).shMemaddrs = t.shMemaddrs ∧
    (bstHOL t).be = t.be ∧
    (bstHOL t).baseAddr = t.baseAddr ∧
    (bstHOL t).topAddr = t.topAddr := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `ext_normalise` (`pan_itreeSemScript.sml:680-689`): record updates on
    the `ext` result commute past `ext`, and `dec_clock` lowers its clock. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_normalise" 680
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holExtNormalise {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (t : Nat) (f : HolFfiState σ)
    (x : HolFiniteMapExact MlS (ValueHOL width))
    (m : RiscV.Word width → HolWordLab width)
    (k : Nat) (ffi : HolFfiState σ) (k' : Nat) (ffi' : HolFfiState σ) :
    ({ (extHOL s t f) with locals := x } : PanSemStateFiniteExact width σ) =
        extHOL { s with locals := x } t f ∧
    { (extHOL s t f) with memory := m } = extHOL { s with memory := m } t f ∧
    { (extHOL s k ffi) with clock := k' } = extHOL s k' ffi ∧
    { (extHOL s k ffi) with ffi := ffi' } = extHOL s k ffi' ∧
    PanSemStateFiniteExact.decClockHOLFinite (extHOL s k f) = extHOL s (k - 1) f := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `bst_normalise` (`pan_itreeSemScript.sml:725-736`): record updates on
    the `bst` result commute past `bst`, and the clock is dropped. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_normalise" 724
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holBstNormalise {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (x : HolFiniteMapExact MlS (ValueHOL width))
    (m : RiscV.Word width → HolWordLab width) (k : Nat) :
    ({ (bstHOL s) with locals := x } : PanBStateFiniteExact width) =
        bstHOL { s with locals := x } ∧
    { (bstHOL s) with globals := x } = bstHOL { s with globals := x } ∧
    { (bstHOL s) with memory := m } = bstHOL { s with memory := m } ∧
    bstHOL { s with locals := x, clock := k } = bstHOL { s with locals := x } ∧
    bstHOL { s with globals := x, clock := k } = bstHOL { s with globals := x } ∧
    bstHOL { s with memory := m, clock := k } = bstHOL { s with memory := m } ∧
    bstHOL { s with clock := k } = bstHOL s := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `ext_bst_id` (`pan_itreeSemScript.sml:767-780`): rebuilding a state
    from its `bst` image and its clock/FFI state gives the state back. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_bst_id" 757
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holExtBstId {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (x : HolFiniteMapExact MlS (ValueHOL width))
    (m : RiscV.Word width → HolWordLab width)
    (k : Nat) (ffi : HolFfiState σ) :
    extHOL (bstHOL s : PanBStateFiniteExact width) s.clock s.ffi = s ∧
    extHOL { bstHOL s with locals := x } s.clock s.ffi = { s with locals := x } ∧
    extHOL { bstHOL s with globals := x } s.clock s.ffi = { s with globals := x } ∧
    extHOL { bstHOL s with memory := m } s.clock s.ffi = { s with memory := m } ∧
    extHOL (emptyLocalsBState (bstHOL s)) s.clock s.ffi =
        PanSemStateFiniteExact.emptyLocalsHOLFinite s ∧
    extHOL (bstHOL s) k s.ffi = { s with clock := k } ∧
    extHOL (bstHOL s) s.clock ffi = { s with ffi := ffi } ∧
    extHOL (bstHOL s) k ffi = { s with clock := k, ffi := ffi } := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `bst_ext_id` (`pan_itreeSemScript.sml:782-794`): dropping the clock and
    FFI state of an `ext` image gives the original bstate back. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_ext_id" 770
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holBstExtId {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (t : Nat) (f : HolFfiState σ)
    (x : HolFiniteMapExact MlS (ValueHOL width))
    (m : RiscV.Word width → HolWordLab width)
    (k : Nat) (ffi : HolFfiState σ) :
    bstHOL (extHOL s t f : PanSemStateFiniteExact width σ) = s ∧
    bstHOL { (extHOL s t f) with locals := x } = { s with locals := x } ∧
    bstHOL { (extHOL s t f) with globals := x } = { s with globals := x } ∧
    bstHOL { (extHOL s t f) with memory := m } = { s with memory := m } ∧
    bstHOL (PanSemStateFiniteExact.emptyLocalsHOLFinite (extHOL s k ffi)) =
        emptyLocalsBState s ∧
    bstHOL (PanSemStateFiniteExact.decClockHOLFinite (extHOL s k ffi)) = s := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Flapjack
