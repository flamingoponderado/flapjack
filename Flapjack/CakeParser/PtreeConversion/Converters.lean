module

public import Flapjack.CakeParser.PtreeConversion.Exact

@[expose] public section

/-!
# Type-syntax converters of the CakeML parse-tree conversion

The mutually recursive `ptree_Type`, `ptree_Typelist2`, `ptree_TypeList1`,
`ptree_PType`, `ptree_TypeName`, `ptree_PTbase`, `ptree_TbaseList`,
`ptree_Dconstructor`, `ptree_DtypeDecl`, `ptree_TypeDec` and
`ptree_TypeAbbrevDec` converters of
`cakeml/semantics/cmlPtreeConversionScript.sml`.  They call each other through
the children of the parse tree, so they are one `mutual` block measured by the
tree size, as in HOL's own recursion.
-/

namespace Flapjack.CakeParser.PtreeConversion.Exact

open Flapjack.Basis.Pure.MlString Flapjack.NamespaceHOL

mutual

/-- Original `ptree_Type_def`: convert a type-syntax subtree at the given
nonterminal, threading the mutually recursive `Typelist2`, `TypeList1` and
`PType` helpers. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_Type_def"]
def ptreeTypeHOL {loc : Type} (nm : CakeParser.Nonterminal) :
    TokenTree Nonterminal loc → Option AstHOL.AstT
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl nm then none
    else if nm = .nType then
      match args with
      | [dt] => (ptreePTypeHOL dt).bind tuplify
      | [dt, arrowt, rt] =>
        if tokcheckHOL arrowt .arrowT then
          match ptreePTypeHOL dt with
          | none => none
          | some dtys =>
            match tuplify dtys with
            | none => none
            | some dty => (ptreeTypeHOL .nType rt).map fun rty => .atfun dty rty
        else none
      | _ => none
    else if nm = .nDType then
      match args with
      | [pt] => ptreeTypeHOL .nTbase pt
      | [dt, opn] =>
        match ptreeTypeHOL .nDType dt with
        | none => none
        | some dty => (ptreeTyopHOL opn).map fun opname => .atapp [dty] opname
      | _ => none
    else if nm = .nTbase then
      match args with
      | [pt] =>
        (Misc.Grammar.destTyvarPT pt).map AstHOL.AstT.atvar <|>
          (ptreeTyopHOL pt).map fun opname => .atapp [] opname
      | [lpart, t, rpart] =>
        if tokcheckHOL lpart .lparT && tokcheckHOL rpart .rparT then
          ptreeTypeHOL .nType t
        else none
      | [lpart, tl, rpart, opn] =>
        if tokcheckHOL lpart .lparT && tokcheckHOL rpart .rparT then
          match ptreeTypelist2HOL tl with
          | none => none
          | some tylist => (ptreeTyopHOL opn).map fun opname => .atapp tylist opname
        else none
      | _ => none
    else none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Typelist2_def`: a comma-separated type list of length at
least two. -/
def ptreeTypelist2HOL {loc : Type} : TokenTree Nonterminal loc → Option (List AstHOL.AstT)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nTypeList2 then none
    else
      match args with
      | [dt, commat, tl'] =>
        if tokcheckHOL commat .commaT then
          match ptreeTypeHOL .nType dt with
          | none => none
          | some ty => (ptreeTypeList1HOL tl').map fun tylist => ty :: tylist
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_TypeList1_def`: a comma-separated type list of length at
least one. -/
def ptreeTypeList1HOL {loc : Type} : TokenTree Nonterminal loc → Option (List AstHOL.AstT)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nTypeList1 then none
    else
      match args with
      | [dt] => (ptreeTypeHOL .nType dt).map fun ty => [ty]
      | [dt, commat, tl] =>
        if tokcheckHOL commat .commaT then
          match ptreeTypeHOL .nType dt with
          | none => none
          | some ty => (ptreeTypeList1HOL tl).map fun tls => ty :: tls
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_PType_def`: the `*`-separated list of `DType`s. -/
def ptreePTypeHOL {loc : Type} : TokenTree Nonterminal loc → Option (List AstHOL.AstT)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nPType then none
    else
      match args with
      | [dtyPt] => (ptreeTypeHOL .nDType dtyPt).map fun dty => [dty]
      | [dtyPt, st, ptyPt] =>
        if tokcheckHOL st .starT then
          match ptreeTypeHOL .nDType dtyPt with
          | none => none
          | some dty => (ptreePTypeHOL ptyPt).map fun ptys => dty :: ptys
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_TypeName_def`: the type-variable list and type name of a
`TypeName` node. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_TypeName_def"]
def ptreeTypeNameHOL : Mlptree → Option (List MlString × MlString)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule = .inl .nTypeName then
      match args with
      | [opt] => (ptreeUQTyopHOL opt).map fun opn => ([], opn)
      | [sym, opt] =>
        match Misc.Grammar.destTyvarPT sym with
        | none => none
        | some tyvn => (ptreeUQTyopHOL opt).map fun opn => ([tyvn], opn)
      | [lp, tyvl, rp, opt] =>
        if tokcheckHOL lp .lparT && tokcheckHOL rp .rparT then
          match ptreeLinfixHOL .nTyVarList .commaT ptreeTyvarNHOL tyvl with
          | none => none
          | some tyvnms => (ptreeUQTyopHOL opt).map fun opn => (tyvnms, opn)
        else none
      | _ => none
    else none

/-- Original `ptree_PTbase_def`: a base type, either a type variable, an
application of no arguments or a parenthesised type. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_PTbase_def"]
def ptreePTbaseHOL {loc : Type} : TokenTree Nonterminal loc → Option AstHOL.AstT
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule = .inl .nPTbase then
      match args with
      | [pt] =>
        (Misc.Grammar.destTyvarPT pt).map AstHOL.AstT.atvar <|>
          (ptreeTyopHOL pt).map fun opname => .atapp [] opname
      | [lpart, t, rpart] =>
        if tokcheckHOL lpart .lparT && tokcheckHOL rpart .rparT then
          ptreeTypeHOL .nType t
        else none
      | _ => none
    else none

/-- Original `ptree_TbaseList_def`: a list of base types. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_TbaseList_def"]
def ptreeTbaseListHOL {loc : Type} : TokenTree Nonterminal loc → Option (List AstHOL.AstT)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule = .inl .nTbaseList then
      match args with
      | [] => some []
      | [ptbPt, restPt] =>
        match ptreePTbaseHOL ptbPt with
        | none => none
        | some b => (ptreeTbaseListHOL restPt).map fun rest => b :: rest
      | _ => none
    else none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Dconstructor_def`: a constructor name and its argument
types. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_Dconstructor_def"]
def ptreeDconstructorHOL {loc : Type} :
    TokenTree Nonterminal loc → Option (MlString × List AstHOL.AstT)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule = .inl .nDconstructor then
      match args with
      | [] => none
      | t :: ts =>
        match ptreeUQConstructorNameHOL t with
        | none => none
        | some cname =>
          match ts with
          | [blist] => (ptreeTbaseListHOL blist).map fun types => (cname, types)
          | _ => none
    else none

/-- Original `ptree_DtypeDecl_def`: one datatype declaration, as
`(type variables, type name, constructors)`. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_DtypeDecl_def"]
def ptreeDtypeDeclHOL :
    Mlptree → Option (List MlString × MlString × List (MlString × List AstHOL.AstT))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule = .inl .nDtypeDecl then
      match args with
      | [tynmPt, eqt, dtcPt] =>
        if tokcheckHOL eqt .equalsT then
          match ptreeTypeNameHOL tynmPt with
          | none => none
          | some tynm =>
            (ptreeLinfixHOL .nDtypeCons .barT ptreeDconstructorHOL dtcPt).map
              fun dtc => (tynm.1, tynm.2, dtc)
        else none
      | _ => none
    else none

/-- Original `ptree_TypeDec_def`: a `datatype` declaration with its
`|`-separated constructor list. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_TypeDec_def"]
def ptreeTypeDecHOL :
    Mlptree → Option (List (List MlString × MlString × List (MlString × List AstHOL.AstT)))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule = .inl .nTypeDec then
      match args with
      | [datatypePt, pt] =>
        if tokcheckHOL datatypePt .datatypeT then
          ptreeLinfixHOL .nDtypeDecls .andT ptreeDtypeDeclHOL pt
        else none
      | _ => none
    else none

/-- Original `ptree_TypeAbbrevDec_def`: a `type` abbreviation declaration. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_TypeAbbrevDec_def"]
def ptreeTypeAbbrevDecHOL : Mlptree → Option AstHOL.Dec
  | .leaf _ => none
  | .node (rule, loc) args =>
    if rule = .inl .nTypeAbbrevDec then
      match args with
      | [typetok, tynm, eqtok, typPt] =>
        if tokcheckHOL typetok .typeT && tokcheckHOL eqtok .equalsT then
          match ptreeTypeNameHOL tynm with
          | none => none
          | some tynmPair =>
            match ptreeTypeHOL .nType typPt with
            | none => none
            | some typ => some (.dtabbrev loc tynmPair.1 tynmPair.2 typ)
        else none
      | _ => none
    else none

end

/-- Original `ptree_OptTypEqn_def`: an optional type equality; `some none`
when the clause is absent and `some (some t)` when the `=` clause converts.
Generic in the location type, as in HOL. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_OptTypEqn_def"]
def ptreeOptTypEqnHOL {loc : Type} :
    TokenTree Nonterminal loc → Option (Option AstHOL.AstT)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nOptTypEqn then none
    else
      match args with
      | [] => some none
      | [eqtok, typPt] =>
        if tokcheckHOL eqtok .equalsT then
          (ptreeTypeHOL .nType typPt).map fun typ => some typ
        else none
      | _ => none

end Flapjack.CakeParser.PtreeConversion.Exact
