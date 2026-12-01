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

/-- Original `EtoPat_def`: a constructor or variable expression as the pattern
with no arguments. HOL's wildcard clause is the `_ => none` fallback. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "EtoPat_def"]
def etoPatHOL : AstHOL.Exp → Option AstHOL.Pat
  | .con x args =>
    match args with
    | [] => some (.pcon x [])
    | _ => none
  | .var (.short n) => some (.pvar n)
  | .var (.long str n) => some (.pcon (some (.long str n)) [])
  | _ => none

/-- Original `Papply_def`: append an argument to a constructor pattern, leaving
any other pattern unchanged. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "Papply_def"]
def papplyHOL (pat arg : AstHOL.Pat) : AstHOL.Pat :=
  match pat with
  | .pcon cn args => .pcon cn (args ++ [arg])
  | _ => pat

/-- Original `maybe_handleRef_def`: wrap the payload of a `Ref` constructor
pattern in a `Pref`. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "maybe_handleRef_def"]
def maybeHandleRefHOL : AstHOL.Pat → AstHOL.Pat
  | .pcon (some (.short nm)) [pat] =>
      if nm = ofString "Ref" then .pref pat else .pcon (some (.short nm)) [pat]
  | p => p

mutual

/-- Original `ptree_Pattern_def`: convert a pattern subtree at the given
nonterminal, threading the mutually recursive `ptree_Plist` and
`ptree_PbaseList1` helpers. Generic in the location type. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_Pattern_def"]
def ptreePatternHOL {loc : Type} (nm : CakeParser.Nonterminal) :
    TokenTree Nonterminal loc → Option AstHOL.Pat
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl nm then none
    else if nm = .nPbase then
      match args with
      | [] => none
      | [vic] =>
        (ptreePatternHOL .nPtuple vic) <|>
          ((ptreeConstructorNameHOL vic).map fun cname => .pcon (some cname) []) <|>
          ((ptreeVHOL vic).map fun vname => .pvar vname) <|>
          ((Misc.Grammar.destLf vic >>= Misc.Grammar.destTokSym) >>= fun t =>
            (CakeParser.destIntT t >>= fun i => some (.plit (.intLit i))) <|>
            (CakeParser.destStringT t >>= fun s => some (.plit (.strLit s))) <|>
            (CakeParser.destCharT t >>= fun c => some (.plit (.char c)))) <|>
          (if tokcheckHOL vic .underbarT then some .pany else none)
      | [lb, rb] =>
        if tokchecklHOL args [.lbrackT, .rbrackT] then
          some (.pcon (some (.short (ofString "[]"))) [])
        else if tokchecklHOL [lb] [.opT] then
          (ptreeOpIDHOL rb).bind etoPatHOL
        else none
      | [lb, plistPt, rb] =>
        if tokchecklHOL [lb, rb] [.lbrackT, .rbrackT] then
          (ptreePlistHOL plistPt).map fun plist =>
            plist.foldr
              (fun p a => .pcon (some (.short (ofString "::"))) [p, a])
              (.pcon (some (.short (ofString "[]"))) [])
        else none
      | _ => none
    else if nm = .nPConApp then
      match args with
      | [] => none
      | [cn] => (ptreeConstructorNameHOL cn).map fun cname => .pcon (some cname) []
      | [cappPt, basePt] =>
        (ptreePatternHOL .nPConApp cappPt).bind fun capp =>
          (ptreePatternHOL .nPbase basePt).map fun base => papplyHOL capp base
      | _ => none
    else if nm = .nPapp then
      match args with
      | [] => none
      | [pb] => ptreePatternHOL .nPbase pb
      | [cappPt, ppt] =>
        (ptreePatternHOL .nPConApp cappPt).bind fun capp =>
          (ptreePatternHOL .nPbase ppt).map fun b => maybeHandleRefHOL (papplyHOL capp b)
      | _ => none
    else if nm = .nPcons then
      match args with
      | [] => none
      | [papt] => ptreePatternHOL .nPapp papt
      | [papt, consT, pconsPt] =>
        if tokcheckHOL consT (.symbolT (ofString "::")) then
          (ptreePatternHOL .nPapp papt).bind fun pa =>
            (ptreePatternHOL .nPcons pconsPt).map fun patt =>
              .pcon (some (.short (ofString "::"))) [pa, patt]
        else none
      | _ => none
    else if nm = .nPas then
      match args with
      | [] => none
      | [papt] => ptreePatternHOL .nPcons papt
      | [vt, asT, papt] =>
        if tokcheckHOL asT .asT then
          (ptreePatternHOL .nPcons papt).bind fun pa =>
            (ptreeVHOL vt).map fun vtt => .pas pa vtt
        else none
      | _ => none
    else if nm = .nPattern then
      match args with
      | [] => none
      | [pas] => ptreePatternHOL .nPas pas
      | [pasPt, colonT, typePt] =>
        if tokcheckHOL colonT .colonT then
          (ptreePatternHOL .nPas pasPt).bind fun pc =>
            (ptreeTypeHOL .nType typePt).map fun ty => .ptannot pc ty
        else none
      | _ => none
    else if nm = .nPtuple then
      match args with
      | [] | [_] => none
      | [lp, rp] =>
        if tokchecklHOL [lp, rp] [.lparT, .rparT] then some (.pcon none []) else none
      | [lp, plPt, rp] =>
        if tokchecklHOL [lp, rp] [.lparT, .rparT] then
          (ptreePlistHOL plPt).bind fun pl =>
            match pl with
            | [] => none
            | [p] => some p
            | _ => some (.pcon none pl)
        else none
      | _ => none
    else none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Plist_def`: the comma-separated list of `nPattern`
patterns. -/
def ptreePlistHOL {loc : Type} : TokenTree Nonterminal loc → Option (List AstHOL.Pat)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nPatternList then none
    else
      match args with
      | [] => none
      | [pPt] => (ptreePatternHOL .nPattern pPt).map fun p => [p]
      | [pPt, ct, pl] =>
        if tokcheckHOL ct .commaT then
          (ptreePatternHOL .nPattern pPt).bind fun hdpat =>
            (ptreePlistHOL pl).map fun tlpats => hdpat :: tlpats
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_PbaseList1_def`: the nonempty list of `nPbase` patterns,
built with HOL's `lift SINGL` and `lift2 CONS`. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_PbaseList1_def"]
def ptreePbaseList1HOL {loc : Type} :
    TokenTree Nonterminal loc → Option (List AstHOL.Pat)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nPbaseList1 then none
    else
      match args with
      | [] => none
      | [pPt] => (ptreePatternHOL .nPbase pPt).map fun p => [p]
      | [pPt, plPt] =>
        (ptreePatternHOL .nPbase pPt).bind fun x =>
          (ptreePbaseList1HOL plPt).map fun y => x :: y
      | _ => none
termination_by ptree => sizeOf ptree

end

end Flapjack.CakeParser.PtreeConversion.Exact
