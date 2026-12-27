module

public import Flapjack.Pancake.Parser.PanPEG
public import Flapjack.Pancake.PanLang.Decl
public import Flapjack.Basis.Pure.MlInt
public import Flapjack.Misc.Option
public import Flapjack.Misc.List.Size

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

private theorem sizeOf_argsNT_lt {loc : Type}
    {tree : ParseTree Token PancakeNT loc}
    {ts : List (ParseTree Token PancakeNT loc)}
    (h : argsNT tree ShapeCombNT = some ts) : sizeOf ts < sizeOf tree := by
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
      have hlt := sizeOf_argsNT_lt _h
      omega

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

end Flapjack.Pancake.Parser
