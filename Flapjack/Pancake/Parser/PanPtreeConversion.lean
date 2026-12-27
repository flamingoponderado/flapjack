module

public import Flapjack.Pancake.Parser.PanPEG
public import Flapjack.Pancake.PanLang.Decl
public import Flapjack.Basis.Pure.MlInt
public import Flapjack.Misc.Option
public import Flapjack.Misc.List.Size
public import Flapjack.Misc.List.Butlast
public import Flapjack.Misc.ListEl
public import Flapjack.Basis.Pure.Mlmap
public import Flapjack.Basis.Pure.MlString.Order
public import Mathlib.Data.Option.NAry

@[expose] public section

/-! `cakeml/pancake/parser/panPtreeConversionScript.sml`: helpers converting the
Pancake parse tree to the word-indexed `panLang` syntax.  The parse-tree
carriers and `pancakeNT` come from `PanPEG`, the exact AST carriers
`ExpHOL`/`ShapeHOL`/`ProgHOL`/`DeclHOL` from `Flapjack.Pancake.PanLang`, and
`mlstring` is the faithful `MlString` carrier. -/
namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Grammar
open Flapjack.Misc.Location
open Flapjack.Pancake.PanLang
open PancakeNT

/-- Original `destLf_def` (`panPtreeConversionScript.sml:25`): the symbol of a
    leaf, and `NONE` for a node. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "destLf_def"]
def destLf {α β γ : Type} : ParseTree α β γ → Option (Symbol α β)
  | .leaf (x, _) => some x
  | .node _ _ => none

/-- Original `destTOK_def` (`panPtreeConversionScript.sml:29`): the token of a
    token symbol, and `NONE` for a nonterminal symbol. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "destTOK_def"]
def destTOK {α β : Type} : Symbol α β → Option α
  | .tok t => some t
  | .nt _ => none

/-- Original `tokcheck_def` (`panPtreeConversionScript.sml:40`): a leaf whose
    token equals `expected`; non-leaves and nonterminal symbols fail.  HOL's
    total equality on the terminal type is rendered by `[DecidableEq α]`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "tokcheck_def"]
def tokcheck {α β γ : Type} [DecidableEq α] (pt : ParseTree α β γ)
    (expected : α) : Bool :=
  match (destLf pt).bind destTOK with
  | some actual => decide (actual = expected)
  | none => false

/-- Original `dest_annot_tok_def` (`panPtreeConversionScript.sml:48`): the
    annotation-comment payload of a leaf token. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "dest_annot_tok_def"]
def destAnnotTok {α β : Type} (pt : ParseTree Token α β) :
    Option (List HolChar) :=
  match (destLf pt).bind destTOK with
  | some (.annotCommentT c) => some c
  | _ => none

/-- Original `kw_def` (`panPtreeConversionScript.sml:54`): a keyword token. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "kw_def"]
def kw (k : Keyword) : Token := .keywordT k

/-- Original `isNT_def` (`panPtreeConversionScript.sml:58`): whether a parse
    node's nonterminal tag is `INL ntm`.  Matching the `INL` payload renders
    HOL's total equality `FST nodeNT = INL ntm` with only `[DecidableEq α]`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "isNT_def"]
def isNT {α β γ : Type} [DecidableEq α]
    (nodeNT : Sum α β × γ) (ntm : α) : Bool :=
  match nodeNT.1 with
  | .inl x => decide (x = ntm)
  | .inr _ => false

/-- Original `argsNT_def` (`panPtreeConversionScript.sml:62`): the children of
    a node headed by `INL ntm`, and `NONE` for a leaf or another nonterminal.
    HOL's total equality on the nonterminal type is rendered by `[DecidableEq]`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "argsNT_def"]
def argsNT {α β γ : Type} [DecidableEq β]
    (tree : ParseTree α β γ) (ntm : β) :
    Option (List (ParseTree α β γ)) :=
  match tree with
  | .leaf _ => none
  | .node nodeNT args =>
      if decide (nodeNT.1 = Sum.inl ntm) then some args else none

/-- Original `is_add_with_carry_def` (`panPtreeConversionScript.sml:68`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "is_add_with_carry_def"]
def isAddWithCarry (s : MlString) : Bool :=
  decide (s = ofString "__add_with_carry__")

/-- Original `conv_int_def` (`panPtreeConversionScript.sml:72`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_int_def"]
def convInt {α β : Type} (tree : ParseTree Token α β) : Option Int :=
  match (destLf tree).bind destTOK with
  | some (.intT n) => some n
  | _ => none

/-- Original `conv_nat_def` (`panPtreeConversionScript.sml:79`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_nat_def"]
def convNat {α β : Type} (tree : ParseTree Token α β) : Option Nat :=
  match convInt tree with
  | some n => if (0 : Int) ≤ n then some n.toNat else none
  | none => none

/-- Original `conv_const_def` (`panPtreeConversionScript.sml:86`): an integer
    leaf wrapped in the width-indexed `ExpHOL.const`, with `i2w` rendered by
    `BitVec.ofInt width`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_const_def"
  (words_as_type_indexed_bitvec)]
def convConst {width : Nat} [NeZero width] {β γ : Type}
    (t : ParseTree Flapjack.Pancake.Parser.Token β γ) : Option (ExpHOL width) :=
  Option.map (fun n => ExpHOL.const (BitVec.ofInt width n)) (convInt t)

/-- Original `conv_ident_def` (`panPtreeConversionScript.sml:90`): an
    identifier leaf decoded from its `char list` payload into `mlstring`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_ident_def"]
def convIdent {α β : Type} (tree : ParseTree Token α β) : Option MlString :=
  match (destLf tree).bind destTOK with
  | some (.identT s) => some (MlString.implode s)
  | _ => none

/-- Original `conv_ffi_ident_def` (`panPtreeConversionScript.sml:97`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_ffi_ident_def"]
def convFfiIdent {α β : Type} (tree : ParseTree Token α β) : Option MlString :=
  match (destLf tree).bind destTOK with
  | some (.foreignIdent s) => some (MlString.implode s)
  | _ => none

/-- Original `conv_var_def` (`panPtreeConversionScript.sml:104`): every bare
    identifier becomes a global variable. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_var_def"
  (words_as_type_indexed_bitvec)]
def convVar {width : Nat} [NeZero width] {β γ : Type}
    (t : ParseTree Flapjack.Pancake.Parser.Token β γ) : Option (ExpHOL width) :=
  Option.map (fun name => ExpHOL.var .global name) (convIdent t)

/-- Original `binaryExps_def` (`panPtreeConversionScript.sml:109`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "binaryExps_def"]
def binaryExps : List PancakeNT := [EOrNT, EXorNT, EAndNT, EAddNT]

/-- Original `panExps_def` (`panPtreeConversionScript.sml:113`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "panExps_def"]
def panExps : List PancakeNT := [EMulNT]

/-- Original `isSubOp_def` (`panPtreeConversionScript.sml:119`): exactly a
    `Sub` operator applied to two expressions. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "isSubOp_def"
  (words_as_type_indexed_bitvec)]
def isSubOp {width : Nat} [NeZero width] : ExpHOL width → Bool
  | .op .sub [_, _] => true
  | _ => false

/-- Original `conv_binop_def` (`panPtreeConversionScript.sml:125`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_binop_def"]
def convBinop {loc : Type} : ParseTree Token PancakeNT loc → Option BinOp
  | .node nodeNT args =>
      if isNT nodeNT AddOpsNT then
        match args with
        | [] => none
        | [leaf] => convBinop leaf
        | _ :: _ :: _ => none
      else none
  | .leaf (sym, l) =>
      let leaf : ParseTree Token PancakeNT loc := .leaf (sym, l)
      if tokcheck leaf .plusT then some .add
      else if tokcheck leaf .minusT then some .sub
      else if tokcheck leaf .andT then some .and
      else if tokcheck leaf .orT then some .or
      else if tokcheck leaf .xorT then some .xor
      else none
termination_by tree => sizeOf tree
decreasing_by
  simp_wf
  omega

/-- Original `conv_panop_def` (`panPtreeConversionScript.sml:141`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_panop_def"]
def convPanop {loc : Type} : ParseTree Token PancakeNT loc → Option PanOp
  | .node nodeNT args =>
      if isNT nodeNT MulOpsNT then
        match args with
        | [] => none
        | [leaf] => convPanop leaf
        | _ :: _ :: _ => none
      else none
  | .leaf (sym, l) =>
      let leaf : ParseTree Token PancakeNT loc := .leaf (sym, l)
      if tokcheck leaf .starT then some .mul
      else none
termination_by tree => sizeOf tree
decreasing_by
  simp_wf
  omega

/-- Original `conv_shift_def` (`panPtreeConversionScript.sml:153`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_shift_def"]
def convShift {loc : Type} : ParseTree Token PancakeNT loc → Option Shift
  | .node nodeNT args =>
      if isNT nodeNT ShiftOpsNT then
        match args with
        | [] => none
        | [leaf] => convShift leaf
        | _ :: _ :: _ => none
      else none
  | .leaf (sym, l) =>
      let leaf : ParseTree Token PancakeNT loc := .leaf (sym, l)
      if tokcheck leaf .lslT then some .lsl
      else if tokcheck leaf .lsrT then some .lsr
      else if tokcheck leaf .asrT then some .asr
      else if tokcheck leaf .rorT then some .ror
      else none
termination_by tree => sizeOf tree
decreasing_by
  simp_wf
  omega

/-- Original `conv_cmp_def` (`panPtreeConversionScript.sml:168`): returns the
    comparison operator and the source's operand-swap flag. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_cmp_def"]
def convCmp {loc : Type} :
    ParseTree Token PancakeNT loc → Option (Cmp × Bool)
  | .node nodeNT args =>
      if isNT nodeNT CmpOpsNT || isNT nodeNT EqOpsNT then
        match args with
        | [] => none
        | [leaf] => convCmp leaf
        | _ :: _ :: _ => none
      else none
  | .leaf (sym, l) =>
      let leaf : ParseTree Token PancakeNT loc := .leaf (sym, l)
      if tokcheck leaf .eqT then some (.equal, false)
      else if tokcheck leaf .neqT then some (.notEqual, false)
      else if tokcheck leaf .lessT then some (.less, false)
      else if tokcheck leaf .geqT then some (.notLess, false)
      else if tokcheck leaf .greaterT then some (.less, true)
      else if tokcheck leaf .leqT then some (.notLess, true)
      else if tokcheck leaf .lowerT then some (.lower, false)
      else if tokcheck leaf .higherT then some (.lower, true)
      else if tokcheck leaf .higheqT then some (.notLower, false)
      else if tokcheck leaf .loweqT then some (.notLower, true)
      else none
termination_by tree => sizeOf tree
decreasing_by
  simp_wf
  omega

/-- Original `conv_default_shape_def` (`panPtreeConversionScript.sml:189`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_default_shape_def"]
def convDefaultShape {α β : Type} (tree : ParseTree Token α β) :
    Option ShapeHOL :=
  match (destLf tree).bind destTOK with
  | some .defaultShT => some .one
  | _ => none

private theorem sizeOf_argsNT_lt {α β γ : Type} [DecidableEq β]
    [SizeOf α] [SizeOf β] [SizeOf γ]
    {tree : ParseTree α β γ} {ntm : β}
    {ts : List (ParseTree α β γ)}
    (h : argsNT tree ntm = some ts) : sizeOf ts < sizeOf tree := by
  cases tree with
  | leaf s =>
      simp only [argsNT] at h
      cases h
  | node nodeNT args =>
      simp only [argsNT] at h
      split at h
      · cases h
        simp_wf
        omega
      · cases h

mutual
  /-- Original `conv_Shape_def` (`panPtreeConversionScript.sml:197`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Shape_def"]
  def convShape {loc : Type} :
      ParseTree Token PancakeNT loc → Option ShapeHOL
    | tree =>
        match convDefaultShape tree with
        | some s => some s
        | none =>
            match convInt tree with
            | some n =>
                if n < (1 : Int) then none
                else if n = 1 then some .one
                else some (.comb (List.replicate n.toNat .one))
            | none =>
                match convIdent tree with
                | some id => some (.named id)
                | none =>
                    match _h : argsNT tree ShapeCombNT with
                    | some ts => Option.map .comb (convShapeList ts)
                    | none => none
    termination_by tree => sizeOf tree
    decreasing_by
      exact sizeOf_argsNT_lt _h

  /-- Flapjack-only list helper for HOL's `OPT_MMAP conv_Shape ts` inside
      `conv_Shape_def`; HOL has no separately named list declaration. -/
  def convShapeList {loc : Type} :
      List (ParseTree Token PancakeNT loc) → Option (List ShapeHOL)
    | [] => some []
    | t :: ts =>
        match convShape t with
        | some sh => Option.map (fun rest => sh :: rest) (convShapeList ts)
        | none => none
    termination_by ts => sizeOf ts
    decreasing_by
      all_goals first | sizeOf_list_dec | decreasing_trivial
end

/-- Original `conv_params_def` (`panPtreeConversionScript.sml:224`): pairs of
    shapes and identifier names, in order; a single trailing tree is an error. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_params_def"]
def convParams {loc : Type} :
    List (ParseTree Token PancakeNT loc) →
      Option (List (MlString × ShapeHOL))
  | [] => some []
  | [_] => none
  | s :: t :: ps =>
      match convShape s with
      | some sh =>
          match convIdent t with
          | some v =>
              Option.map (fun rest => (v, sh) :: rest) (convParams ps)
          | none => none
      | none => none

mutual
  /-- Original `conv_Exp_def` list clause `conv_ArgList`
      (`panPtreeConversionScript.sml:245`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convArgList {width : Nat} [NeZero width] {loc : Type}
      (tree : Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) :
      Option (List (ExpHOL width)) :=
    if tokcheck tree .notT then some []
    else
      match _h : argsNT tree ArgListNT with
      | some (t :: ts) => convExpList (t :: ts)
      | _ => none
  termination_by sizeOf tree
  decreasing_by
    exact sizeOf_argsNT_lt _h

  /-- Original `conv_Exp_def` list clause `conv_FieldList`
      (`panPtreeConversionScript.sml:250`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convFieldList {width : Nat} [NeZero width] {loc : Type}
      (tree : Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) :
      Option (List (MlString × ExpHOL width)) :=
    match _h : argsNT tree NmdFieldListNT with
    | some (t :: ts) => convFields (t :: ts)
    | _ => none
  termination_by sizeOf tree
  decreasing_by
    exact sizeOf_argsNT_lt _h

  /-- Original `conv_Exp_def` clause `conv_Field`
      (`panPtreeConversionScript.sml:255`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convField {width : Nat} [NeZero width] {loc : Type}
      (tree : Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) :
      Option (MlString × ExpHOL width) :=
    match _h : argsNT tree NmdFieldNT with
    | some [t1, t2] =>
        (convIdent t1).bind fun fld =>
          (convExp t2).map fun exp => (fld, exp)
    | _ => none
  termination_by sizeOf tree
  decreasing_by
    have hlt := sizeOf_argsNT_lt _h
    have hmem : t2 ∈ [t1, t2] := by simp
    have hmemlt := List.sizeOf_lt_of_mem hmem
    exact Nat.lt_trans hmemlt hlt

  /-- Original `conv_Exp_def` clause `conv_Exp`
      (`panPtreeConversionScript.sml:261`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convExp {width : Nat} [NeZero width] {loc : Type} :
      Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT loc →
        Option (ExpHOL width)
    | .node nodeNT args =>
        if isNT nodeNT EFieldNT then
          match args with
          | [] => none
          | [t] => convExp t
          | t :: rest =>
              List.foldl
                (fun e t' =>
                  match e with
                  | none => none
                  | some expr =>
                      match convNat t' with
                      | some n => some (.rfield n expr)
                      | none =>
                          match convIdent t' with
                          | some i => some (.nfield i expr)
                          | none => none)
                (convExp t) rest
        else if isNT nodeNT RawStructNT then
          match args with
          | [ts] => (convArgList ts).map fun es => .rstruct es
          | _ => none
        else if isNT nodeNT NmdStructNT then
          match args with
          | [t1, t2] =>
              (convIdent t1).bind fun nm =>
                (convFieldList t2).map fun flds => .nstruct nm flds
          | _ => none
        else if isNT nodeNT ENotNT then
          match args with
          | [t] => convExp t
          | [_, t] => (convExp t).map fun e => .cmp .equal (.const 0) e
          | _ => none
        else if isNT nodeNT ELoadByteNT then
          match args with
          | [t] => (convExp t).map fun e => .loadByte e
          | _ => none
        else if isNT nodeNT ELoad32NT then
          match args with
          | [t] => (convExp t).map fun e => .load32 e
          | _ => none
        else if isNT nodeNT ELoadNT then
          match args with
          | [t1, t2] =>
              (convShape t1).bind fun s =>
                (convExp t2).map fun e => .load s e
          | _ => none
        else if isNT nodeNT ECmpNT || isNT nodeNT EEqNT then
          match args with
          | [e] => convExp e
          | [e1, op, e2] =>
              (convExp e1).bind fun e1' =>
                (convCmp op).bind fun p =>
                  (convExp e2).map fun e2' =>
                    if p.2 then .cmp p.1 e2' e1' else .cmp p.1 e1' e2'
          | _ => none
        else if isNT nodeNT ExpNT then
          match args with
          | [e] => convExp e
          | e1 :: rest =>
              (convExpList (e1 :: rest)).map fun es =>
                .cmp .notEqual (.const 0) (.op .or es)
          | [] => none
        else if isNT nodeNT EBoolAndNT then
          match args with
          | [e] => convExp e
          | e1 :: rest =>
              (convExpList (e1 :: rest)).map fun es =>
                .op .and (es.map fun e => .cmp .notEqual (.const 0) e)
          | [] => none
        else if isNT nodeNT EShiftNT then
          match args with
          | e :: es => (convExp e).bind (convShifts es)
          | [] => none
        else if binaryExps.any (fun nt => isNT nodeNT nt) then
          match args with
          | [] => none
          | e :: es => (convExp e).bind (convBinExps es)
        else if panExps.any (fun nt => isNT nodeNT nt) then
          match args with
          | [] => none
          | e :: es => (convExp e).bind (convPanops es)
        else none
    | .leaf (sym, l) =>
        let leaf :
            Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
              PancakeNT loc :=
          .leaf (sym, l)
        if tokcheck leaf (kw .baseK) then some .baseAddr
        else if tokcheck leaf (kw .topK) then some .topAddr
        else if tokcheck leaf (kw .biwK) then some .bytesInWord
        else if tokcheck leaf (kw .trueK) then some (.const 1)
        else if tokcheck leaf (kw .falseK) then some (.const 0)
        else convConst leaf <|> convVar leaf
  termination_by tree => sizeOf tree
  decreasing_by
    all_goals first
      | sizeOf_list_dec
      | (simp_wf
         omega)

  /-- Original `conv_Exp_def` list clause `conv_binaryExps`
      (`panPtreeConversionScript.sml:351`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convBinExps {width : Nat} [NeZero width] {loc : Type} :
      List (Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) →
        ExpHOL width → Option (ExpHOL width)
    | [], res => some res
    | [_], _ => none
    | t1 :: t2 :: ts, res =>
        (convBinop t1).bind fun op =>
          (convExp t2).bind fun e =>
            match res with
            | .op bop es =>
                if bop ≠ op || isSubOp res then
                  convBinExps ts (.op op [res, e])
                else
                  convBinExps ts (.op bop (es ++ [e]))
            | e' => convBinExps ts (.op op [e', e])
  termination_by ts _ => sizeOf ts
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial

  /-- Original `conv_Exp_def` list clause `conv_panops`
      (`panPtreeConversionScript.sml:365`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convPanops {width : Nat} [NeZero width] {loc : Type} :
      List (Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) →
        ExpHOL width → Option (ExpHOL width)
    | [], res => some res
    | [_], _ => none
    | t1 :: t2 :: ts, res =>
        (convPanop t1).bind fun op =>
          (convExp t2).bind fun e =>
            match res with
            | .panop _ _ => convPanops ts (.panop op [res, e])
            | e' => convPanops ts (.panop op [e', e])
  termination_by ts _ => sizeOf ts
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial

  /-- Original `conv_Exp_def` list clause `conv_shifts`
      (`panPtreeConversionScript.sml:378`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Exp_def"
    (words_as_type_indexed_bitvec)]
  def convShifts {width : Nat} [NeZero width] {loc : Type} :
      List (Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) →
        ExpHOL width → Option (ExpHOL width)
    | [], res => some res
    | [_], _ => none
    | t1 :: t2 :: ts, res =>
        (convShift t1).bind fun op =>
          (convExp t2).bind fun e =>
            convShifts ts (.shift op res e)
  termination_by ts _ => sizeOf ts
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial

  /-- Flapjack-only list helper for `OPT_MMAP conv_Exp` in `conv_Exp_def`;
      HOL has no separately named list declaration. -/
  def convExpList {width : Nat} [NeZero width] {loc : Type} :
      List (Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) →
        Option (List (ExpHOL width))
    | [] => some []
    | t :: ts =>
        (convExp t).bind fun e =>
          (convExpList ts).map fun rest => e :: rest
  termination_by ts => sizeOf ts
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial

  /-- Flapjack-only list helper for `OPT_MMAP conv_Field` in `conv_Exp_def`;
      HOL has no separately named list declaration. -/
  def convFields {width : Nat} [NeZero width] {loc : Type} :
      List (Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT loc) →
        Option (List (MlString × ExpHOL width))
    | [] => some []
    | t :: ts =>
        (convField t).bind fun f =>
          (convFields ts).map fun rest => f :: rest
  termination_by ts => sizeOf ts
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial
end

/-- Original `conv_NonRecStmt_def` (`panPtreeConversionScript.sml:404`): all
    statements that cannot contain `Prog` nodes as children. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_NonRecStmt_def"
  (words_as_type_indexed_bitvec)]
def convNonRecStmt {width : Nat} [NeZero width] {loc : Type} :
    Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT loc →
      Option (ProgHOL width)
  | .node nodeNT args =>
      if isNT nodeNT AssignNT then
        match args with
        | [dst, src] =>
            Option.map₂ (fun name e => .assign .global name e)
              (convIdent dst) (convExp src)
        | _ => none
      else if isNT nodeNT StoreNT then
        match args with
        | [dst, src] =>
            Option.map₂ (fun a b => .store a b) (convExp dst) (convExp src)
        | _ => none
      else if isNT nodeNT StoreByteNT then
        match args with
        | [dst, src] =>
            Option.map₂ (fun a b => .storeByte a b) (convExp dst) (convExp src)
        | _ => none
      else if isNT nodeNT Store32NT then
        match args with
        | [dst, src] =>
            Option.map₂ (fun a b => .store32 a b) (convExp dst) (convExp src)
        | _ => none
      else if isNT nodeNT SharedLoadNT then
        match args with
        | [v, e] =>
            Option.map₂ (fun name addr => .shMemLoad .opW .global name addr)
              (convIdent v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedLoadByteNT then
        match args with
        | [v, e] =>
            Option.map₂ (fun name addr => .shMemLoad .op8 .global name addr)
              (convIdent v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedLoad16NT then
        match args with
        | [v, e] =>
            Option.map₂ (fun name addr => .shMemLoad .op16 .global name addr)
              (convIdent v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedLoad32NT then
        match args with
        | [v, e] =>
            Option.map₂ (fun name addr => .shMemLoad .op32 .global name addr)
              (convIdent v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedStoreNT then
        match args with
        | [v, e] =>
            Option.map₂ (fun a b => .shMemStore .opW a b)
              (convExp v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedStoreByteNT then
        match args with
        | [v, e] =>
            Option.map₂ (fun a b => .shMemStore .op8 a b)
              (convExp v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedStore16NT then
        match args with
        | [v, e] =>
            Option.map₂ (fun a b => .shMemStore .op16 a b)
              (convExp v) (convExp e)
        | _ => none
      else if isNT nodeNT SharedStore32NT then
        match args with
        | [v, e] =>
            Option.map₂ (fun a b => .shMemStore .op32 a b)
              (convExp v) (convExp e)
        | _ => none
      else if isNT nodeNT ExtCallNT then
        match args with
        | [name, ptr, clen, array, alen] =>
            (convFfiIdent name).bind fun name' =>
              (convExp ptr).bind fun ptr' =>
                (convExp clen).bind fun clen' =>
                  (convExp array).bind fun array' =>
                    (convExp alen).map fun alen' =>
                      .extCall name' ptr' clen' array' alen'
        | _ => none
      else if isNT nodeNT ThrowNT then
        match args with
        | [id, e] =>
            (convIdent id).bind fun eid =>
              (convExp e).map fun e' => .raise eid e'
        | _ => none
      else if isNT nodeNT ReturnNT then
        match args with
        | [e] => (convExp e).map fun e' => .return e'
        | _ => none
      else none
  | .leaf (sym, l) =>
      let leaf :
          Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
            PancakeNT loc :=
        .leaf (sym, l)
      if tokcheck leaf (kw .skipK) then some .skip
      else if tokcheck leaf (kw .brK) then some .break
      else if tokcheck leaf (kw .contK) then some .continue
      else if tokcheck leaf (kw .ticK) then some .tick
      else
        match destAnnotTok leaf with
        | some c => some (.annot (ofString "@") (MlString.implode c))
        | none => none

/-- Original `parsetree_locs_def` (`panPtreeConversionScript.sml:527`): the
    pair of source positions on a parse-tree root. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "parsetree_locs_def"]
def parsetreeLocs {α β : Type} : ParseTree α β Locs → Locn × Locn
  | .leaf (_, .locs p1 p2) => (p1, p2)
  | .node (_, .locs p1 p2) _ => (p1, p2)

/-- Original `posn_string_def` (`panPtreeConversionScript.sml:534`): a source
    position rendered as an `mlstring`, using `num_to_str` (HOL `toString`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "posn_string_def"]
def posnString : Locn → MlString
  | .posn lnum cnum =>
      strcat (strcat (Flapjack.Basis.Pure.MlInt.numToStr lnum)
        (ofString ":")) (Flapjack.Basis.Pure.MlInt.numToStr cnum)
  | .eofPt => ofString "EOF"
  | .unknownPt => ofString "UNKNOWN"

/-- Original `locs_comment_def` (`panPtreeConversionScript.sml:540`): a
    parenthesised rendering of two source positions. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "locs_comment_def"]
def locsComment : Locn × Locn → MlString
  | (p1, p2) =>
      MlString.concat [ofString "(", posnString p1, ofString " ",
        posnString p2, ofString ")"]

/-- Original `add_locs_annot_def` (`panPtreeConversionScript.sml:549`): wrap a
    program in a location annotation `Seq (Annot "location" comment) prog`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "add_locs_annot_def"
  (words_as_type_indexed_bitvec)]
def addLocsAnnot {width : Nat} [NeZero width] {α β : Type}
    (ptree : ParseTree α β Locs) (prog : ProgHOL width) : ProgHOL width :=
  .seq (.annot (ofString "location") (locsComment (parsetreeLocs ptree))) prog

/-- Original `conv_Dec_def` (`panPtreeConversionScript.sml:555`): a `DecNT`
    node with shape, identifier and expression payloads. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Dec_def"
  (words_as_type_indexed_bitvec)]
def convDec {width : Nat} [NeZero width] :
    Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT Locs →
      Option (ShapeHOL × MlString × ExpHOL width)
  | .node nodeNT args =>
      if isNT nodeNT DecNT then
        match args with
        | [sh, id, e] =>
            (convShape sh).bind fun sh' =>
              (convIdent id).bind fun v =>
                (convExp e).map fun e' => (sh', v, e')
        | _ => none
      else none
  | .leaf _ => none

/-- Original `conv_GlobalDec_def` (`panPtreeConversionScript.sml:571`): a
    `GlobalDecNT` node with shape, identifier and expression payloads. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_GlobalDec_def"
  (words_as_type_indexed_bitvec)]
def convGlobalDec {width : Nat} [NeZero width] :
    Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT Locs →
      Option (ShapeHOL × MlString × ExpHOL width)
  | .node nodeNT args =>
      if isNT nodeNT GlobalDecNT then
        match args with
        | [sh, id, e] =>
            (convShape sh).bind fun sh' =>
              (convIdent id).bind fun v =>
                (convExp e).map fun e' => (sh', v, e')
        | _ => none
      else none
  | .leaf _ => none

/-- Original `conv_ExnDec_def` (`panPtreeConversionScript.sml:587`): an
    `ExnDecNT` node's identifier and shape. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_ExnDec_def"]
def convExnDec {loc : Type} (tree : ParseTree Token PancakeNT loc) :
    Option (MlString × ShapeHOL) :=
  match argsNT tree ExnDecNT with
  | some [id, sh] =>
      (convIdent id).bind fun eid =>
        (convShape sh).map fun sh' => (eid, sh')
  | _ => none

/-- Original `conv_DecCall_def` (`panPtreeConversionScript.sml:598`): a
    `DecCallNT` node with shape, identifiers and optional argument list. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_DecCall_def"
  (words_as_type_indexed_bitvec)]
def convDecCall {width : Nat} [NeZero width] :
    Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT Locs →
      Option (ShapeHOL × MlString × MlString × List (ExpHOL width))
  | .node nodeNT args =>
      if isNT nodeNT DecCallNT then
        match args with
        | s :: i :: e :: ts =>
            (convShape s).bind fun s' =>
              (convIdent i).bind fun i' =>
                (convIdent e).bind fun e' =>
                  (match ts with
                   | [] => some []
                   | arg :: _ => convArgList arg).bind fun args' =>
                    some (s', i', e', args')
        | _ => none
      else none
  | .leaf _ => none

/-- Original `conv_Ret_def` (`panPtreeConversionScript.sml:615`): the return
    marker, wildcard return and identifier return forms. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Ret_def"]
def convRet {loc : Type} (tree : ParseTree Token PancakeNT loc) :
    Option (Option (Option (VarKind × MlString))) :=
  if tokcheck tree (kw .retK) then
    some none
  else if tokcheck tree .notT then
    some (some none)
  else
    match argsNT tree RetNT with
    | some [id] =>
        (convIdent id).map fun var => some (some (.global, var))
    | _ => none

private theorem sizeOf_holButlast_le {α : Type} [SizeOf α] :
    ∀ (xs : List α), sizeOf (holButlast xs) ≤ sizeOf xs
  | [] => by simp [holButlast]
  | [x] => by simp [holButlast]
  | x :: y :: ys => by
      have h1 : holButlast (x :: y :: ys) = x :: holButlast (y :: ys) := by
        simp only [holButlast, List.cons_ne_nil, ite_false]
      have ih := sizeOf_holButlast_le (α := α) (y :: ys)
      rw [h1]
      simp only [List.cons.sizeOf_spec] at ih ⊢
      omega

private theorem sizeOf_getLast_lt {α : Type} [SizeOf α] {l : List α}
    (h : l ≠ []) : sizeOf (l.getLast h) < sizeOf l :=
  List.sizeOf_lt_of_mem (List.getLast_mem h)

private theorem sizeOf_getLast_tail_lt_node {α β γ : Type}
    [SizeOf α] [SizeOf β] [SizeOf γ]
    {nodeNT : Sum β Nat × γ} {t : ParseTree α β γ}
    {l : List (ParseTree α β γ)} {h : l ≠ []} :
    sizeOf (l.getLast h) <
      sizeOf (.node nodeNT (t :: l) : ParseTree α β γ) := by
  have hlt := sizeOf_getLast_lt (l := l) h
  simp_wf
  omega

private theorem sizeOf_cons_holButlast_lt_node {α β γ : Type}
    [SizeOf α] [SizeOf β] [SizeOf γ]
    {nodeNT : Sum β Nat × γ} {t u : ParseTree α β γ}
    {us : List (ParseTree α β γ)} :
    sizeOf (t :: holButlast (u :: us)) <
      sizeOf (.node nodeNT (t :: u :: us) : ParseTree α β γ) := by
  have hle := sizeOf_holButlast_le (α := ParseTree α β γ) (u :: us)
  simp only [List.cons.sizeOf_spec] at hle
  simp_wf
  omega

mutual
  /-- Original `conv_Prog_def` (`panPtreeConversionScript.sml:629`). HOL's
      `LAST ts` under the `ts ≠ []` guard is rendered by the computable
      `List.getLast` at the nonempty pattern `u :: us`; HOL's
      `MAP conv_Prog (t :: butlast ts)` is `convProgList (t :: holButlast
      (u :: us))`, with `List.getLast` selecting the last element on the
      guarded nonempty argument. -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_Prog_def"
    (words_as_type_indexed_bitvec)]
  def convProg {width : Nat} [NeZero width] :
      Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT Locs →
        Option (ProgHOL width)
    | .node nodeNT args =>
        if isNT nodeNT DecNT then
          match args with
          | [d, p] =>
              (convDec d).bind fun triple =>
                let sh := triple.1
                let v := triple.2.1
                let e' := triple.2.2
                (convProg p).map fun p' =>
                  addLocsAnnot (α := Token) (β := PancakeNT)
                    (.node nodeNT [d, p]) (.dec v sh e' p')
          | _ => none
        else if isNT nodeNT IfNT then
          match args with
          | [e, p1, p2] =>
              (convExp e).bind fun e' =>
                (convProg p1).bind fun p1' =>
                  (convProg p2).map fun p2' =>
                    addLocsAnnot (α := Token) (β := PancakeNT)
                      (.node nodeNT [e, p1, p2]) (.ite e' p1' p2')
          | _ => none
        else if isNT nodeNT WhileNT then
          match args with
          | [e, p] =>
              (convExp e).bind fun e' =>
                (convProg p).map fun p' =>
                  addLocsAnnot (α := Token) (β := PancakeNT)
                    (.node nodeNT [e, p]) (.while e' p')
          | _ => none
        else if isNT nodeNT DecCallNT then
          match args with
          | [dec, p] =>
              (convDecCall dec).bind fun quad =>
                let s' := quad.1
                let i' := quad.2.1
                let e' := quad.2.2.1
                let args' := quad.2.2.2
                (convProg p).map fun p' =>
                  if isAddWithCarry e' then
                    addLocsAnnot (α := Token) (β := PancakeNT)
                      (.node nodeNT [dec, p])
                      (.dec i' s' (shapeValHOL s')
                        (.seq (.primitive i' .addCarry args') p'))
                  else
                    addLocsAnnot (α := Token) (β := PancakeNT)
                      (.node nodeNT [dec, p])
                      (.decCall i' s' e' args' p')
          | _ => none
        else if isNT nodeNT HandleNT then
          match args with
          | [ret, f, ts, eid, id, p] =>
              (convRet ret).bind fun r' =>
                r'.bind fun r'' =>
                  (convIdent f).bind fun fname =>
                    (convArgList ts).bind fun args' =>
                      (convIdent eid).bind fun ename =>
                        (convIdent id).bind fun evar =>
                          (convProg p).map fun prog =>
                            addLocsAnnot (α := Token) (β := PancakeNT)
                              (.node nodeNT [ret, f, ts, eid, id, p])
                              (.call (some (r'', some (ename, evar, prog)))
                                fname args')
          | _ => none
        else if isNT nodeNT CallNT then
          match args with
          | [r, e, args] =>
              (convRet r).bind fun r' =>
                (convIdent e).bind fun e' =>
                  (convArgList args).bind fun args' =>
                    if isAddWithCarry e' then
                      match r' with
                      | some (some (_, vn)) =>
                          some (addLocsAnnot (α := Token) (β := PancakeNT)
                            (.node nodeNT [r, e, args])
                            (.primitive vn .addCarry args'))
                      | _ => none
                    else
                      some (addLocsAnnot (α := Token) (β := PancakeNT)
                        (.node nodeNT [r, e, args])
                        (.call ((r').map fun x => (x, none)) e' args'))
          | _ => none
        else if isNT nodeNT ProgNT then
          match args with
          | [] => none
          | [t] => convProg t
          | t :: u :: us =>
              List.foldr
                (fun (t' : Option (ProgHOL width))
                  (p : Option (ProgHOL width)) =>
                  Option.map₂ (fun a b => .seq a b) t' p)
                (convProg ((u :: us).getLast (by simp)))
                (convProgList (t :: holButlast (u :: us)))
        else
          (convNonRecStmt (.node nodeNT args)).map fun p =>
            addLocsAnnot (α := Token) (β := PancakeNT)
              (.node nodeNT args) p
    | .leaf (sym, l) =>
        (convNonRecStmt (.leaf (sym, l))).map fun p =>
          addLocsAnnot (α := Token) (β := PancakeNT) (.leaf (sym, l)) p
  termination_by tree => sizeOf tree
  decreasing_by
    all_goals first
      | sizeOf_list_dec
      | exact sizeOf_getLast_tail_lt_node
      | exact sizeOf_cons_holButlast_lt_node
      | (simp_wf
         omega)

  /-- Flapjack-only list helper for `MAP conv_Prog` in `conv_Prog_def`; HOL
      has no separately named list declaration. -/
  def convProgList {width : Nat} [NeZero width] :
      List (Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
        PancakeNT Locs) →
        List (Option (ProgHOL width))
    | [] => []
    | t :: ts => convProg t :: convProgList ts
  termination_by ts => sizeOf ts
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial
end

/-- Original `conv_inline_def` (`panPtreeConversionScript.sml:724`): the
    `inline` keyword and `NoinlineT` marker map to `Bool`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_inline_def"]
def convInline {α β : Type} (tree : ParseTree Token α β) : Option Bool :=
  match (destLf tree).bind destTOK with
  | some (.keywordT .inlineK) => some true
  | some .noinlineT => some false
  | _ => none

/-- Original `conv_export_def` (`panPtreeConversionScript.sml:732`): the
    `export` keyword and `StaticT` marker map to `Bool`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_export_def"]
def convExport {α β : Type} (tree : ParseTree Token α β) : Option Bool :=
  match (destLf tree).bind destTOK with
  | some (.keywordT .exportK) => some true
  | some .staticT => some false
  | _ => none

/-- Original `conv_FieldNameList_def` (`panPtreeConversionScript.sml:740`):
    convert a `FieldNameListNT` node's children as shape/name parameters. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_FieldNameList_def"]
def convFieldNameList {loc : Type} (tree : ParseTree Token PancakeNT loc) :
    Option (List (MlString × ShapeHOL)) :=
  match argsNT tree FieldNameListNT with
  | some args => convParams args
  | _ => none

/-- Original `conv_StructName_def` (`panPtreeConversionScript.sml:747`): the
    struct name and field list of a `StructNameNT` node. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_StructName_def"]
def convStructName :
    ParseTree Token PancakeNT Locs →
      Option (MlString × List (MlString × ShapeHOL))
  | .node nodeNT args =>
      if isNT nodeNT StructNameNT then
        match args with
        | [id, flds] =>
            (convIdent id).bind fun nm =>
              (convFieldNameList flds).map fun flds' => (nm, flds')
        | _ => none
      else none
  | .leaf _ => none

/-- Original `conv_TopDec_def` (`panPtreeConversionScript.sml:762`): convert a
    function node, or fall back to global declaration, struct name or exception
    declaration. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_TopDec_def"
  (words_as_type_indexed_bitvec)]
def convTopDec {width : Nat} [NeZero width] :
    Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT Locs →
      Option (DeclHOL width)
  | tree =>
      match argsNT tree FunNT with
      | some [i, e, sh, n, ps, c] =>
          match argsNT ps ParamListNT with
          | some args =>
              (convParams args).bind fun ps' =>
                (convProg c).bind fun body =>
                  (convIdent n).bind fun n' =>
                    (convInline i).bind fun i' =>
                      (convExport e).bind fun e' =>
                        (convShape sh).map fun sh' =>
                          .function
                            { name := n', inline := i', exported := e',
                              params := ps', body := body, returnShape := sh' }
          | _ => none
      | _ =>
          match convGlobalDec tree with
          | some (sh, v, e) => some (.decl sh v e)
          | none =>
              match convStructName tree with
              | some (nm, flds) => some (.name nm flds)
              | none =>
                  match convExnDec tree with
                  | some (eid, sh) => some (.exnDecl eid sh)
                  | none => none

/-- Original `conv_TopDecList_def` (`panPtreeConversionScript.sml:788`):
    convert the top-declaration list, skipping annotation-comment nodes. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "conv_TopDecList_def"
  (words_as_type_indexed_bitvec)]
def convTopDecList {width : Nat} [NeZero width] :
    Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token PancakeNT Locs →
      Option (List (DeclHOL width))
  | tree =>
      match _h : argsNT tree TopDecListNT with
      | some [] => some []
      | some [_] => none
      | some [f, tree'] =>
          match destAnnotTok f with
          | some _ => convTopDecList tree'
          | none =>
              match convTopDec f with
              | some f' =>
                  match convTopDecList tree' with
                  | some fs => some (f' :: fs)
                  | none => none
              | none => none
      | _ => none
  termination_by tree => sizeOf tree
  decreasing_by
    all_goals
      have hlt := sizeOf_argsNT_lt _h
      have hmem : tree' ∈ [f, tree'] := by simp
      have hmemlt := List.sizeOf_lt_of_mem hmem
      exact Nat.lt_trans hmemlt hlt

/-- Original `parse_to_ast_def` (`panPtreeConversionScript.sml:809`): parse
    one statement and convert its tree to a program. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "parse_to_ast_def"
  (words_as_type_indexed_bitvec)]
noncomputable def parseToAst {width : Nat} [NeZero width] (s : List HolChar) :
    Option (ProgHOL width) :=
  match parseStatement (pancakeLex s) with
  | some e => convProg e
  | none => none

/-- Original `collect_globals_def` (`panPtreeConversionScript.sml:816`): the
    reviewed CakeML mlmap (`(mlstring, unit) map`, not a HOL `|->` finite map)
    of global `Decl` names, ordered by `MlString.Order.compare`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "collect_globals_def"
  (words_as_type_indexed_bitvec)]
noncomputable def collectGlobals {width : Nat} [NeZero width] :
    List (DeclHOL width) →
      Flapjack.Basis.Pure.Mlmap.Mlmap MlString Unit
  | [] => Flapjack.Basis.Pure.Mlmap.empty
      Flapjack.Basis.Pure.MlString.Order.compare
  | d :: ds =>
      match d with
      | .decl _ v _ =>
          Flapjack.Basis.Pure.Mlmap.insert (collectGlobals ds) v ()
      | _ => collectGlobals ds

private theorem sizeOf_exp_nstruct_snd_lt {width : Nat} [NeZero width]
    {nm : MlString} {flds : List (MlString × ExpHOL width)}
    {p : MlString × ExpHOL width} (h : p ∈ flds) :
    sizeOf p.2 < sizeOf (.nstruct nm flds : ExpHOL width) := by
  have hp := List.sizeOf_lt_of_mem h
  obtain ⟨a, b⟩ := p
  simp only [Prod.mk.sizeOf_spec] at hp
  simp_wf
  omega

mutual
  /-- Original `localise_exp_def` (`panPtreeConversionScript.sml:824`):
      rewrite variable kinds to local when the name is in the reviewed mlmap.
      HOL's `localise_exp` has no `Load32` clause, so `Load32` falls through
      the catch-all and stays unlocalised, as in `Flapjack/Parser/Localise.lean`. -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "localise_exp_def"
    (words_as_type_indexed_bitvec)]
  def localiseExp {width : Nat} [NeZero width] {β : Type}
      (ls : Flapjack.Basis.Pure.Mlmap.Mlmap MlString β) :
      ExpHOL width → ExpHOL width
    | .var varkind varname =>
        match Flapjack.Basis.Pure.Mlmap.lookup ls varname with
        | none => .var varkind varname
        | some _ => .var .local varname
    | .rstruct exps => .rstruct (localiseExps ls exps)
    | .rfield index exp => .rfield index (localiseExp ls exp)
    | .nstruct nm flds =>
        .nstruct nm (flds.map fun p => (p.1, localiseExp ls p.2))
    | .nfield fld exp => .nfield fld (localiseExp ls exp)
    | .load shape exp => .load shape (localiseExp ls exp)
    | .loadByte exp => .loadByte (localiseExp ls exp)
    | .op binop exps => .op binop (localiseExps ls exps)
    | .panop panop exps => .panop panop (localiseExps ls exps)
    | .cmp cmp exp1 exp2 =>
        .cmp cmp (localiseExp ls exp1) (localiseExp ls exp2)
    | .shift shift exp1 exp2 =>
        .shift shift (localiseExp ls exp1) (localiseExp ls exp2)
    | e => e
  termination_by e => sizeOf e
  decreasing_by
    all_goals first
      | sizeOf_list_dec
      | (refine sizeOf_exp_nstruct_snd_lt ?_
         assumption)
      | decreasing_trivial

  /-- Original `localise_exps` (the list clause of `localise_exp_def`,
      `panPtreeConversionScript.sml:842`). -/
  @[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "localise_exp_def"
    (words_as_type_indexed_bitvec)]
  def localiseExps {width : Nat} [NeZero width] {β : Type}
      (ls : Flapjack.Basis.Pure.Mlmap.Mlmap MlString β) :
      List (ExpHOL width) → List (ExpHOL width)
    | [] => []
    | e :: es => localiseExp ls e :: localiseExps ls es
  termination_by es => sizeOf es
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial
end

private theorem sizeOf_call_handler_lt {width : Nat} [NeZero width]
    {call : Option (Option (VarKind × MlString) ×
      Option (MlString × MlString × ProgHOL width))}
    {name : MlString} {exps : List (ExpHOL width)}
    {h : MlString × MlString × ProgHOL width}
    (hcall : ∃ p : Option (VarKind × MlString) ×
      Option (MlString × MlString × ProgHOL width),
      call = some p ∧ p.2 = some h) :
    sizeOf h.2.2 < sizeOf (.call call name exps : ProgHOL width) := by
  obtain ⟨p, hc, hh⟩ := hcall
  rw [hc]
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y, z⟩ := h
  change sizeOf z < sizeOf (ProgHOL.call (some (a, b)) name exps)
  change b = some (x, y, z) at hh
  rw [hh]
  simp_wf
  omega

/-- Original `localise_prog_def` (`panPtreeConversionScript.sml:844`): rewrite
    program variables to local using the reviewed mlmap of bound names. HOL's
    `localise_prog` has no `Store32` clause, so `Store32` falls through the
    catch-all and stays unlocalised, as in `Flapjack/Parser/Localise.lean`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "localise_prog_def"
  (words_as_type_indexed_bitvec)]
def localiseProg {width : Nat} [NeZero width]
    (ls : Flapjack.Basis.Pure.Mlmap.Mlmap MlString Unit) :
    ProgHOL width → ProgHOL width
  | .dec varname shape exp prog =>
      .dec varname shape (localiseExp ls exp)
        (localiseProg
          (Flapjack.Basis.Pure.Mlmap.insert ls varname ()) prog)
  | .assign varkind varname exp =>
      .assign
        (match Flapjack.Basis.Pure.Mlmap.lookup ls varname with
         | none => varkind
         | some _ => .local)
        varname (localiseExp ls exp)
  | .primitive varname pop exps =>
      .primitive varname pop (exps.map (localiseExp ls))
  | .store exp1 exp2 =>
      .store (localiseExp ls exp1) (localiseExp ls exp2)
  | .storeByte exp1 exp2 =>
      .storeByte (localiseExp ls exp1) (localiseExp ls exp2)
  | .seq prog1 prog2 =>
      .seq (localiseProg ls prog1) (localiseProg ls prog2)
  | .ite exp prog1 prog2 =>
      .ite (localiseExp ls exp) (localiseProg ls prog1) (localiseProg ls prog2)
  | .while exp prog =>
      .while (localiseExp ls exp) (localiseProg ls prog)
  | .call call name exps =>
      .call
        (call.map fun p =>
          (p.1.map fun info =>
              ((match Flapjack.Basis.Pure.Mlmap.lookup ls info.2 with
                | none => info.1
                | some _ => .local), info.2),
           p.2.map fun h =>
             (h.1, h.2.1,
               localiseProg (Flapjack.Basis.Pure.Mlmap.insert ls h.2.1 ())
                 h.2.2)))
        name (exps.map (localiseExp ls))
  | .decCall varname shape fname exps prog =>
      .decCall varname shape fname (exps.map (localiseExp ls))
        (localiseProg
          (Flapjack.Basis.Pure.Mlmap.insert ls varname ()) prog)
  | .extCall funname exp1 exp2 exp3 exp4 =>
      .extCall funname (localiseExp ls exp1) (localiseExp ls exp2)
        (localiseExp ls exp3) (localiseExp ls exp4)
  | .raise eid exp => .raise eid (localiseExp ls exp)
  | .return exp => .return (localiseExp ls exp)
  | .shMemLoad opsize varkind varname exp =>
      .shMemLoad opsize
        (match Flapjack.Basis.Pure.Mlmap.lookup ls varname with
         | none => varkind
         | some _ => .local)
        varname (localiseExp ls exp)
  | .shMemStore opsize exp1 exp2 =>
      .shMemStore opsize (localiseExp ls exp1) (localiseExp ls exp2)
  | p => p
termination_by p => sizeOf p
decreasing_by
  all_goals first
    | sizeOf_list_dec
    | (refine sizeOf_call_handler_lt ?_
       exact ⟨_, by assumption, by assumption⟩)
    | (simp_wf
       omega)

/-- Original `localise_topdec_def` (`panPtreeConversionScript.sml:901`):
    localise function bodies using their parameter names and the reviewed
    CakeML mlmap wrapper (not a HOL `|->` finite map). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "localise_topdec_def"
  (words_as_type_indexed_bitvec)]
def localiseTopDec {width : Nat} [NeZero width]
    (ls : Flapjack.Basis.Pure.Mlmap.Mlmap MlString Unit) :
    DeclHOL width → DeclHOL width
  | .decl sh v e => .decl sh v e
  | .name nm fld => .name nm fld
  | .exnDecl nm sh => .exnDecl nm sh
  | .function fi =>
      .function { fi with
        body := localiseProg
          (List.foldl
            (fun m p => Flapjack.Basis.Pure.Mlmap.insert m p ())
            ls (fi.params.map Prod.fst)) fi.body }

/-- Original `localise_topdecs_def` (`panPtreeConversionScript.sml:909`): map
    `localise_topdec` starting from the empty reviewed mlmap with
    `MlString.Order.compare`. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "localise_topdecs_def"
  (words_as_type_indexed_bitvec)]
noncomputable def localiseTopDecs {width : Nat} [NeZero width]
    (decs : List (DeclHOL width)) : List (DeclHOL width) :=
  decs.map
    (localiseTopDec (Flapjack.Basis.Pure.Mlmap.empty
      Flapjack.Basis.Pure.MlString.Order.compare))

/-- Original `parse_topdecs_to_ast_def` (`panPtreeConversionScript.sml:913`):
    lex, parse and convert to localised top-level declarations. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml"
  "parse_topdecs_to_ast_def" (words_as_type_indexed_bitvec)]
noncomputable def parseTopDecsToAst {width : Nat} [NeZero width]
    (s : List HolChar) :
    Sum (List (DeclHOL width)) (List (MlString × Locs)) :=
  match safePancakeLex s with
  | .inl toks =>
      match parse toks with
      | .inl e =>
          match convTopDecList e with
          | some funs => .inl (localiseTopDecs funs)
          | none => .inr [(ofString "Parse tree conversion failed", unknownLoc)]
      | .inr err => .inr err
  | .inr err => .inr err

end Flapjack.Pancake.Parser
