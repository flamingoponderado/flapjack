module

public import Flapjack.Pancake.Semantics.PanSem.StateExactFiniteMap

@[expose] public section

/-!
# The `pan_itreeSem` `bstate` carrier

HOL `pan_itreeSem$bstate` (`cakeml/pancake/semantics/pan_itreeSemScript.sml:13-31`)
is the `panSem$state` record without the `clock` and `ffi` components.  Its
`locals`, `globals`, `code` and `eshapes` fields are HOL finite maps (`|->`),
its `memory` field is a plain `'a word -> 'a word_lab` function, its
`memaddrs`/`sh_memaddrs` fields are `('a word) set`s and its `base_addr`/
`top_addr` fields are `'a word`.

`PanBStateExact` is the broad counterpart with unrestricted lookup functions
(the analogue of `PanSemStateExact`), and `PanBStateFiniteExact` is the
reviewed canonical carrier whose four `|->` fields use `HolFiniteMapExact`.
The `fmap_as_finite_support` qualifier records that translation and the
`words_as_type_indexed_bitvec` qualifier records HOL's type-indexed `'a word`
as `RiscV.Word width` with `[NeZero width]` (HOL finite types are nonempty).
The two carriers are invertibly related (see `toExact`/`ofExact` and the
canonical witness `holFmapAsFiniteSupportWitness`).
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL StructContextExact ProgHOL ExpHOL)
open Flapjack.Pancake.PanLang (isWfShapeExactHOL structContextLookupHOL)

/-- Broad counterpart of HOL `pan_itreeSem$bstate`: the same eleven fields in
    the same order, with the four finite-map fields as unrestricted lookups. -/
structure PanBStateExact (width : Nat) [NeZero width] where
  locals : MlS → Option (ValueHOL width)
  globals : MlS → Option (ValueHOL width)
  structs : StructContextExact
  code : MlS → Option (List (MlS × ShapeHOL) × ProgHOL width × ShapeHOL)
  eshapes : MlS → Option ShapeHOL
  memory : RiscV.Word width → HolWordLab width
  memaddrs : RiscV.Word width → Prop
  shMemaddrs : RiscV.Word width → Prop
  be : Bool
  baseAddr : RiscV.Word width
  topAddr : RiscV.Word width

/-- Field-wise finite support of the broad `bstate`: each `MlS`-keyed map field
    has a finite list of keys covering every defined lookup, matching the HOL
    `|->` fields. -/
def PanBStateExact.FiniteSupport {width : Nat} [NeZero width]
    (state : PanBStateExact width) : Prop :=
  (∃ keys : List MlS, ∀ key, state.locals key ≠ none → key ∈ keys) ∧
  (∃ keys : List MlS, ∀ key, state.globals key ≠ none → key ∈ keys) ∧
  (∃ keys : List MlS, ∀ key, state.code key ≠ none → key ∈ keys) ∧
  (∃ keys : List MlS, ∀ key, state.eshapes key ≠ none → key ∈ keys)

/-- Reviewed canonical carrier for HOL `pan_itreeSem$bstate`: the same eleven
    fields in HOL's order, with the four `|->` fields represented by
    `HolFiniteMapExact` and HOL's `'a word` by `RiscV.Word width`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bstate"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
structure PanBStateFiniteExact (width : Nat) [NeZero width] where
  locals : HolFiniteMapExact MlS (ValueHOL width)
  globals : HolFiniteMapExact MlS (ValueHOL width)
  structs : StructContextExact
  code : HolFiniteMapExact MlS (List (MlS × ShapeHOL) × ProgHOL width × ShapeHOL)
  eshapes : HolFiniteMapExact MlS ShapeHOL
  memory : RiscV.Word width → HolWordLab width
  memaddrs : RiscV.Word width → Prop
  shMemaddrs : RiscV.Word width → Prop
  be : Bool
  baseAddr : RiscV.Word width
  topAddr : RiscV.Word width

namespace PanBStateFiniteExact

/-- Forget the finite-support witnesses, reading every map through `.lookup`. -/
def toExact {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) :
    PanBStateExact width where
  locals := state.locals.lookup
  globals := state.globals.lookup
  structs := state.structs
  code := state.code.lookup
  eshapes := state.eshapes.lookup
  memory := state.memory
  memaddrs := state.memaddrs
  shMemaddrs := state.shMemaddrs
  be := state.be
  baseAddr := state.baseAddr
  topAddr := state.topAddr

/-- The forgetful projection lands in the finite-support subtype of the broad
    carrier. -/
theorem toExact_finiteSupport {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) : state.toExact.FiniteSupport :=
  ⟨state.locals.finiteSupport, state.globals.finiteSupport,
    state.code.finiteSupport, state.eshapes.finiteSupport⟩

/-- Rebuild the canonical carrier from a broad state with finite support. -/
def ofExact {width : Nat} [NeZero width]
    (state : PanBStateExact width) (h : state.FiniteSupport) :
    PanBStateFiniteExact width where
  locals := { lookup := state.locals, finiteSupport := h.1 }
  globals := { lookup := state.globals, finiteSupport := h.2.1 }
  structs := state.structs
  code := { lookup := state.code, finiteSupport := h.2.2.1 }
  eshapes := { lookup := state.eshapes, finiteSupport := h.2.2.2 }
  memory := state.memory
  memaddrs := state.memaddrs
  shMemaddrs := state.shMemaddrs
  be := state.be
  baseAddr := state.baseAddr
  topAddr := state.topAddr

/-- One roundtrip: `toExact` after `ofExact` is the identity on a finite-support
    broad state. -/
theorem toExact_ofExact {width : Nat} [NeZero width]
    (state : PanBStateExact width) (h : state.FiniteSupport) :
    (ofExact state h).toExact = state := rfl

/-- The other roundtrip: `ofExact` after `toExact` is the identity on the
    canonical carrier; the `finiteSupport` proofs are propositionally
    irrelevant. -/
theorem ofExact_toExact {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) :
    ofExact state.toExact state.toExact_finiteSupport = state := by
  cases state
  rfl

/-- Canonical kernel witness for the `fmap_as_finite_support` qualifier: the
    canonical carrier is invertibly related to the broad one. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] :
    (∀ (state : PanBStateExact width) (h : state.FiniteSupport),
        (ofExact state h).toExact = state) ∧
    (∀ state : PanBStateFiniteExact width,
        ofExact state.toExact state.toExact_finiteSupport = state) :=
  ⟨fun state h => toExact_ofExact state h, fun state => ofExact_toExact state⟩

end PanBStateFiniteExact

/-- HOL `empty_locals_def`: `empty_locals s = s with locals := FEMPTY`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "empty_locals_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def emptyLocalsBState {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) : PanBStateFiniteExact width :=
  { state with locals := HolFiniteMapExact.empty }

/-- HOL `set_var_def`: `set_var v value s = s with locals := s.locals |+ (v,value)`.
    HOL's `|+` is the canonical `HolFiniteMapExact.update`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_var_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def setVarBState {width : Nat} [NeZero width]
    (name : MlS) (value : ValueHOL width) (state : PanBStateFiniteExact width) :
    PanBStateFiniteExact width :=
  { state with locals := state.locals.update (name, value) }

/-- HOL `set_global_def`: `set_global v value s = s with globals := s.globals |+ (v,value)`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_global_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def setGlobalBState {width : Nat} [NeZero width]
    (name : MlS) (value : ValueHOL width) (state : PanBStateFiniteExact width) :
    PanBStateFiniteExact width :=
  { state with globals := state.globals.update (name, value) }

/-- HOL `set_kvar_def`: local updates write `locals`, global updates write
    `globals`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_kvar_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def setKvarBState {width : Nat} [NeZero width]
    (kind : VarKind) (name : MlS) (value : ValueHOL width)
    (state : PanBStateFiniteExact width) : PanBStateFiniteExact width :=
  match kind with
  | .local => setVarBState name value state
  | .global => setGlobalBState name value state

/-- HOL `lookup_kvar_def`: the selected `FLOOKUP` of the locals or globals. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "lookup_kvar_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def lookupKvarBState {width : Nat} [NeZero width]
    (kind : VarKind) (name : MlS) (state : PanBStateFiniteExact width) :
    Option (ValueHOL width) :=
  match kind with
  | .local => state.locals.lookup name
  | .global => state.globals.lookup name

/-- HOL `is_valid_value_def`: compare the stored value's shape with the
    candidate's; an absent variable is invalid.  HOL infers the candidate's
    word width independently of the state's (`γ v`), so `valueWidth` is a
    separate width parameter. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "is_valid_value_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def isValidValueBState {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) (kind : VarKind) (name : MlS)
    {valueWidth : Nat} [NeZero valueWidth] (value : ValueHOL valueWidth) : Bool :=
  match lookupKvarBState kind name state with
  | some existing => shapeEqHOL (shapeOfHOLExact value) (shapeOfHOLExact existing)
  | none => false

/-! ## The `eval_def` evaluator over `bstate`

HOL `pan_itreeSem$eval_def` (`pan_itreeSemScript.sml:79-158`) has the same
fifteen clauses as `panSem$eval_def`; only the state carrier differs (`bstate`
has no `clock`/`ffi`). The clauses below mirror the reviewed `evalHOLExact`
rendering clause for clause over the broad `PanBStateExact`; the tagged
`evalBStateHOLFinite` delegates through `toExact` like `evalHOLFinite` does. -/

mutual
  /-- Function-backed rendering of HOL `pan_itreeSem$eval` over the broad
      `bstate`; untagged because its map fields are unrestricted functions. -/
  def evalBStateHOLExact {width : Nat} [NeZero width]
      (state : PanBStateExact width) [DecidablePred state.memaddrs] :
      ExpHOL width → Option (ValueHOL width)
    | .const value => some (.val (.word value))
    | .var kind name =>
        match kind with
        | .local => state.locals name
        | .global => state.globals name
    | .rstruct fields => (evalListBStateHOLExact state fields).map ValueHOL.rStruct
    | .rfield index value =>
        match evalBStateHOLExact state value with
        | some (.rStruct values) => values[index]?
        | _ => none
    | .nstruct name fields =>
        match structContextLookupHOL name state.structs with
        | none => none
        | some info =>
            if info.fields.map Prod.fst = fields.map Prod.fst then
              match evalListFieldsBStateHOLExact state fields with
              | none => none
              | some fieldValues =>
                  if ((info.fields.map Prod.snd).zip
                      (fieldValues.map (fun pair => shapeOfHOLExact pair.2))).all
                      (fun pair => shapeEqHOL pair.1 pair.2) then
                    some (.nStruct name fieldValues)
                  else none
            else none
    | .nfield name value =>
        match evalBStateHOLExact state value with
        | some (.nStruct structName values) =>
            if (structContextLookupHOL structName state.structs).isSome then
              lookupFieldHOL name values
            else none
        | _ => none
    | .load shape address =>
        if isWfShapeExactHOL state.structs shape then
          match evalBStateHOLExact state address with
          | some (.val (.word word)) =>
              memLoadHOLExact shape word state.memaddrs state.memory state.structs
          | _ => none
        else none
    | .load32 address =>
        match evalBStateHOLExact state address with
        | some (.val (.word word)) =>
            (panMemLoad32HOL state.memory state.memaddrs state.be word).map
              (fun value => .val (.word (BitVec.ofNat width value.toNat)))
        | _ => none
    | .loadByte address =>
        match evalBStateHOLExact state address with
        | some (.val (.word word)) =>
            (panMemLoadByteHOL state.memory state.memaddrs state.be word).map
              (fun value => .val (.word (BitVec.ofNat width value.toNat)))
        | _ => none
    | .op operator arguments =>
        match evalListBStateHOLExact state arguments with
        | some values =>
            if values.all valueIsWord then
              (wordOpHOL operator (values.map valueWord)).map
                (fun word => .val (.word word))
            else none
        | none => none
    | .panop operator arguments =>
        match evalListBStateHOLExact state arguments with
        | some values =>
            if values.all valueIsWord then
              (panOpHOL operator (values.map valueWord)).map
                (fun word => .val (.word word))
            else none
        | none => none
    | .cmp operator left right =>
        match evalBStateHOLExact state left, evalBStateHOLExact state right with
        | some (.val (.word leftWord)), some (.val (.word rightWord)) =>
            some (.val (.word
              (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL operator leftWord rightWord
               then 1 else 0)))
        | _, _ => none
    | .shift operator left right =>
        match evalBStateHOLExact state left, evalBStateHOLExact state right with
        | some (.val (.word leftWord)), some (.val (.word rightWord)) =>
            (wordShiftHOL operator leftWord rightWord.toNat).map
              (fun word => .val (.word word))
        | _, _ => none
    | .baseAddr => some (.val (.word state.baseAddr))
    | .topAddr => some (.val (.word state.topAddr))
    | .bytesInWord => some (.val (.word (bytesInWordHOL width)))

  /-- Untagged `OPT_MMAP eval` list step over the broad `bstate`. -/
  def evalListBStateHOLExact {width : Nat} [NeZero width]
      (state : PanBStateExact width) [DecidablePred state.memaddrs] :
      List (ExpHOL width) → Option (List (ValueHOL width))
    | [] => some []
    | expression :: rest =>
        match evalBStateHOLExact state expression, evalListBStateHOLExact state rest with
        | some value, some values => some (value :: values)
        | _, _ => none

  /-- Untagged named-struct field-expression step over the broad `bstate`. -/
  def evalListFieldsBStateHOLExact {width : Nat} [NeZero width]
      (state : PanBStateExact width) [DecidablePred state.memaddrs] :
      List (MlS × ExpHOL width) → Option (List (MlS × ValueHOL width))
    | [] => some []
    | (name, expression) :: rest =>
        match evalBStateHOLExact state expression, evalListFieldsBStateHOLExact state rest with
        | some value, some values => some ((name, value) :: values)
        | _, _ => none
end

/-- HOL `pan_itreeSem$eval_def` over the reviewed `bstate` carrier: the same
    fifteen clauses as `evalHOLFinite`, delegating through `toExact`. The four
    `|->` fields and HOL's type-indexed `'a word` are recorded by the two
    qualifiers. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_def"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
def evalBStateHOLFinite {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [h : DecidablePred state.memaddrs] :
    ExpHOL width → Option (ValueHOL width) :=
  @evalBStateHOLExact width _ state.toExact h

/-- Projection equality: the tagged evaluator is the broad one applied to
    `toExact`. -/
@[simp] theorem evalBStateHOLFinite_eq_toExact {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [h : DecidablePred state.memaddrs]
    (expression : ExpHOL width) :
    evalBStateHOLFinite state expression =
      @evalBStateHOLExact width _ state.toExact h expression := rfl

end Flapjack
