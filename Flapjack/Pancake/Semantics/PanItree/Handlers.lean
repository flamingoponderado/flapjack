module

public import Flapjack.Misc.Itree
public import Flapjack.Pancake.PanLang.Exp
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

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL sizeOfShapeWithContextHOL)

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

end Flapjack
