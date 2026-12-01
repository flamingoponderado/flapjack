module

public import Flapjack.CakeParser.PtreeConversion.Converters

@[expose] public section

/-!
# Expression and declaration converters of the CakeML parse-tree conversion

The mutually recursive `ptree_Expr`, `ptree_Exprlist`, `ptree_AndFDecls`,
`ptree_FDecl`, `ptree_LetDecs`, `ptree_LetDec`, `ptree_PEs`, `ptree_PE`,
`ptree_PEsfx` and `ptree_Eseq` converters of
`cakeml/semantics/cmlPtreeConversionScript.sml`, the signature-line helpers
`ptree_SpecLine`, `ptree_SpeclineList` and `ptree_SignatureValue`, and the
mutually recursive `ptree_Decl`/`ptree_Decls`/`ptree_Structure` and
`ptree_TopLevelDecs`/`ptree_NonETopLevelDecs` converters.  All of them are
generic in the location type, as in HOL, and are measured by the tree size.
-/

namespace Flapjack.CakeParser.PtreeConversion.Exact

open Flapjack.Basis.Pure.MlString Flapjack.NamespaceHOL

mutual

/-- Original `ptree_Expr_def`'s `ptree_Expr`: convert an expression subtree at
the given nonterminal, wrapping the result in `bind_loc` at the node's
location. Generic in the location type. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_Expr_def"]
def ptreeExprHOL (ent : CakeParser.Nonterminal) :
    Mlptree → Option AstHOL.Exp
  | .leaf _ => none
  | .node (rule, nodeLoc) subs =>
    (if rule = .inl ent then
      if ent = .nEbase then
        match subs with
        | [] => none
        | [single] =>
          (ptreeEliteralHOL single) <|>
            ((ptreeFQVHOL single).map fun s => .var s) <|>
            ((ptreeConstructorNameHOL single).map fun cname => .con (some cname) []) <|>
            (ptreeExprHOL .nEtuple single)
        | [lp, rp] =>
          if tokchecklHOL [lp, rp] [.lparT, .rparT] then some (.con none [])
          else if tokchecklHOL [lp, rp] [.lbrackT, .rbrackT] then
            some (.con (some (.short (ofString "[]"))) [])
          else if tokcheckHOL lp .opT then ptreeOpIDHOL rp
          else none
        | [lpart, pt, rpart] =>
          if tokcheckHOL lpart .lparT then
            if tokcheckHOL rpart .rparT then (ptreeEseqHOL pt).bind eseqEncode else none
          else if tokchecklHOL [lpart, rpart] [.lbrackT, .rbrackT] then
            (ptreeExprlistHOL .nElist1 pt).map fun elist =>
              elist.foldr
                (fun e acc => .con (some (.short (ofString "::"))) [e, acc])
                (.con (some (.short (ofString "[]"))) [])
          else none
        | [lett, letdecsPt, intok, ept, endt] =>
          if tokchecklHOL [lett, intok, endt] [.letT, .inT, .endT] then
            (ptreeLetDecsHOL letdecsPt).bind fun letdecs =>
              (ptreeEseqHOL ept).bind fun eseq =>
                (eseqEncode eseq).map fun e =>
                  letdecs.foldr
                    (fun df acc =>
                      match df with
                      | .inl (p, e0) => letFromPat p e0 acc
                      | .inr fds => .letrec fds acc)
                    e
          else none
        | _ => none
      else if ent = .nEapp then
        match subs with
        | [] => none
        | [t1] => ptreeExprHOL .nEbase t1
        | [t1, t2] =>
          (ptreeExprHOL .nEapp t1).bind fun a1 =>
            (ptreeExprHOL .nEbase t2).map fun a2 => mkAstApp a1 a2
        | _ => none
      else if ent = .nEtuple then
        match subs with
        | [lpart, el2, rpart] =>
          if tokchecklHOL [lpart, rpart] [.lparT, .rparT] then
            (ptreeExprlistHOL .nElist2 el2).map fun es => .con none es
          else none
        | _ => none
      else if ent = .nEmult then
        match subs with
        | [t1] => ptreeExprHOL .nEapp t1
        | [t1, opt, t2] =>
          (ptreeExprHOL .nEmult t1).bind fun a1 =>
            (ptreeOpHOL opt).bind fun aop =>
              (ptreeExprHOL .nEapp t2).map fun a2 => mkBinop aop a1 a2
        | _ => none
      else if ent = .nEadd then
        match subs with
        | [t1] => ptreeExprHOL .nEmult t1
        | [t1, opt, t2] =>
          (ptreeExprHOL .nEadd t1).bind fun a1 =>
            (ptreeOpHOL opt).bind fun aop =>
              (ptreeExprHOL .nEmult t2).map fun a2 => mkBinop aop a1 a2
        | _ => none
      else if ent = .nElistop then
        match subs with
        | [t1] => ptreeExprHOL .nEadd t1
        | [t1, opt, t2] =>
          (ptreeExprHOL .nEadd t1).bind fun a1 =>
            (ptreeOpHOL opt).bind fun aop =>
              (ptreeExprHOL .nElistop t2).map fun a2 => mkBinop aop a1 a2
        | _ => none
      else if ent = .nErel then
        match subs with
        | [t1] => ptreeExprHOL .nElistop t1
        | [t1, opt, t2] =>
          (ptreeExprHOL .nErel t1).bind fun a1 =>
            (ptreeOpHOL opt).bind fun aop =>
              (ptreeExprHOL .nElistop t2).map fun a2 => mkBinop aop a1 a2
        | _ => none
      else if ent = .nEcomp then
        match subs with
        | [t1] => ptreeExprHOL .nErel t1
        | [t1, opt, t2] =>
          (ptreeExprHOL .nEcomp t1).bind fun a1 =>
            (ptreeOpHOL opt).bind fun aop =>
              (ptreeExprHOL .nErel t2).map fun a2 => mkBinop aop a1 a2
        | _ => none
      else if ent = .nEbefore then
        match subs with
        | [t1] => ptreeExprHOL .nEcomp t1
        | [t1, opt, t2] =>
          if tokcheckHOL opt (.alphaT (ofString "before")) then
            (ptreeExprHOL .nEbefore t1).bind fun a1 =>
              (ptreeExprHOL .nEcomp t2).map fun a2 =>
                mkBinop (.short (ofString "before")) a1 a2
          else none
        | _ => none
      else if ent = .nEtyped then
        match subs with
        | [ePt] => ptreeExprHOL .nEbefore ePt
        | [ePt, colon, tyPt] =>
          if tokcheckHOL colon .colonT then
            (ptreeExprHOL .nEbefore ePt).bind fun e =>
              (ptreeTypeHOL .nType tyPt).map fun ty => .tannot e ty
          else none
        | _ => none
      else if ent = .nElogicAND then
        match subs with
        | [t1] => ptreeExprHOL .nEtyped t1
        | [t1, andt, t2] =>
          if tokcheckHOL andt .andalsoT then
            (ptreeExprHOL .nElogicAND t1).bind fun a1 =>
              (ptreeExprHOL .nEtyped t2).map fun a2 => .log .andalso a1 a2
          else none
        | _ => none
      else if ent = .nElogicOR then
        match subs with
        | [t1] => ptreeExprHOL .nElogicAND t1
        | [t1, ort, t2] =>
          if tokcheckHOL ort .orelseT then
            (ptreeExprHOL .nElogicOR t1).bind fun a1 =>
              (ptreeExprHOL .nElogicAND t2).map fun a2 => .log .orelse a1 a2
          else none
        | _ => none
      else if ent = .nEhandle then
        match subs with
        | [pt] => ptreeExprHOL .nElogicOR pt
        | [e1pt, handlet, entPt] =>
          if tokcheckHOL handlet .handleT then
            (ptreeExprHOL .nElogicOR e1pt).bind fun e =>
              (ptreePEsHOL entPt).map fun pes => .handle e pes
          else none
        | _ => none
      else if ent = .nE then
        match subs with
        | [t] => ptreeExprHOL .nEhandle t
        | [raiset, ept] =>
          if tokcheckHOL raiset .raiseT then
            (ptreeExprHOL .nE ept).map fun e => .raise e
          else none
        | [fnt, pnt, arrowt, entPt] =>
          (if tokchecklHOL [fnt, arrowt] [.fnT, .darrowT] then
            (ptreePatternHOL .nPattern pnt).bind fun p =>
              (ptreeExprHOL .nE entPt).map fun e => mkFun p e
          else none) <|>
          (if tokchecklHOL [fnt, arrowt] [.caseT, .ofT] then
            (ptreeExprHOL .nE pnt).bind fun e =>
              (ptreePEsHOL entPt).map fun pes => .mat e pes
          else none)
        | [ift, g, thent, te, elset, ee] =>
          if tokchecklHOL [ift, thent, elset] [.ifT, .thenT, .elseT] then
            (ptreeExprHOL .nE g).bind fun a1 =>
              (ptreeExprHOL .nE te).bind fun a2 =>
                (ptreeExprHOL .nE ee).map fun a3 => .if_ a1 a2 a3
          else none
        | _ => none
      else none
    else none) >>= fun e => some (bindLoc e nodeLoc)
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_Exprlist`: a comma-separated expression
list, at `nElist1` (at least one) or `nElist2` (at least two). HOL's `nm`
parameter is unused in the body and is kept for the same signature. -/
def ptreeExprlistHOL (_nm : CakeParser.Nonterminal) :
    Mlptree → Option (List AstHOL.Exp)
  | .leaf _ => none
  | .node (rule, _) subs =>
    if rule = .inl .nElist1 then
      match subs with
      | [sing] => (ptreeExprHOL .nE sing).map fun e => [e]
      | [e, ct, el1] =>
        if tokcheckHOL ct .commaT then
          (ptreeExprHOL .nE e).bind fun front =>
            (ptreeExprlistHOL .nElist1 el1).map fun back => front :: back
        else none
      | _ => none
    else if rule = .inl .nElist2 then
      match subs with
      | [e, ct, el1] =>
        if tokcheckHOL ct .commaT then
          (ptreeExprHOL .nE e).bind fun front =>
            (ptreeExprlistHOL .nElist1 el1).map fun back => front :: back
        else none
      | _ => none
    else none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_AndFDecls`: the `and`-separated list of
function declarations. -/
def ptreeAndFDeclsHOL :
    Mlptree → Option (List (MlString × MlString × AstHOL.Exp))
  | .leaf _ => none
  | .node (rule, _) subs =>
    if rule ≠ .inl .nAndFDecls then none
    else
      match subs with
      | [single] => (ptreeFDeclHOL single).map fun fdec => [fdec]
      | [fdecsPt, andt, fdecPt] =>
        if tokcheckHOL andt .andT then
          (ptreeAndFDeclsHOL fdecsPt).bind fun fdecs =>
            (ptreeFDeclHOL fdecPt).map fun fdec => fdecs ++ [fdec]
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_FDecl`: one function declaration, with
the curried body built by folding `mkFun` over the pattern list. -/
def ptreeFDeclHOL :
    Mlptree → Option (MlString × MlString × AstHOL.Exp)
  | .leaf _ => none
  | .node (rule, _) subs =>
    if rule ≠ .inl .nFDecl then none
    else
      match subs with
      | [fnamePt, patsPt, eqt, bodyPt] =>
        if tokcheckHOL eqt .equalsT then
          (ptreeVHOL fnamePt).bind fun fname =>
            (ptreePbaseList1HOL patsPt).bind fun ps =>
              (oHD ps).bind fun p1 =>
                (ptreeExprHOL .nE bodyPt).map fun body0 =>
                  (fname, dePat p1 (ps.tail.foldr mkFun body0))
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_LetDecs`: the `;`-separated list of
`let` declarations. -/
def ptreeLetDecsHOL :
    Mlptree →
      Option (List (Sum (AstHOL.Pat × AstHOL.Exp) (List (MlString × MlString × AstHOL.Exp))))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nLetDecs then none
    else
      match args with
      | [] => some []
      | [ldPt, ldsPt] =>
        if tokcheckHOL ldPt .semicolonT then ptreeLetDecsHOL ldsPt
        else
          (ptreeLetDecHOL ldPt).bind fun ld =>
            (ptreeLetDecsHOL ldsPt).map fun lds => ld :: lds
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_LetDec`: one `fun`/`and` or `val` `let`
declaration. -/
def ptreeLetDecHOL :
    Mlptree →
      Option (Sum (AstHOL.Pat × AstHOL.Exp) (List (MlString × MlString × AstHOL.Exp)))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nLetDec then none
    else
      match args with
      | [funtok, andfdeclsPt] =>
        if tokcheckHOL funtok .funT then
          (ptreeAndFDeclsHOL andfdeclsPt).map fun fds => .inr fds
        else none
      | [valtok, pPt, eqtok, ePt] =>
        if tokchecklHOL [valtok, eqtok] [.valT, .equalsT] then
          (ptreePatternHOL .nPattern pPt).bind fun p =>
            (ptreeExprHOL .nE ePt).map fun e => .inl (p, e)
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_PEs`: the list of `pattern => expr`
match clauses. -/
def ptreePEsHOL :
    Mlptree → Option (List (AstHOL.Pat × AstHOL.Exp))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nPEs then none
    else
      match args with
      | [patternPt, arrowPt, pePt] =>
        if tokcheckHOL arrowPt .darrowT then
          (ptreePatternHOL .nPattern patternPt).bind fun pat =>
            (ptreePEHOL pePt).map fun (e, pes) => (pat, e) :: pes
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_PE`: one match arm together with the
remaining arms, threading the `handle`/`if` continuation. -/
def ptreePEHOL :
    Mlptree → Option (AstHOL.Exp × List (AstHOL.Pat × AstHOL.Exp))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nPE then none
    else
      match args with
      | [eorraisePt, pesfxPt] =>
        (if tokcheckHOL eorraisePt .raiseT then
          (ptreePEHOL pesfxPt).map fun (e, pes) => (.raise e, pes)
        else none) <|>
        ((ptreeExprHOL .nElogicOR eorraisePt).bind fun e =>
          (ptreePEsfxHOL pesfxPt).map fun (handlep, pes) =>
            if handlep then (.handle e pes, []) else (e, pes))
      | [fncaseTok, epatPt, arrowofTok, lastPt] =>
        (if tokchecklHOL [fncaseTok, arrowofTok] [.fnT, .darrowT] then
          (ptreePatternHOL .nPattern epatPt).bind fun pat =>
            (ptreeExprHOL .nE lastPt).map fun e => (mkFun pat e, [])
        else none) <|>
        (if tokchecklHOL [fncaseTok, arrowofTok] [.caseT, .ofT] then
          (ptreeExprHOL .nE epatPt).bind fun e =>
            (ptreePEsHOL lastPt).map fun pes => (.mat e pes, [])
        else none)
      | [iftok, gePt, thentok, thenPt, elsetok, elsePt] =>
        if tokchecklHOL [iftok, thentok, elsetok] [.ifT, .thenT, .elseT] then
          (ptreeExprHOL .nE gePt).bind fun ge =>
            (ptreeExprHOL .nE thenPt).bind fun te =>
              (ptreePEHOL elsePt).map fun (ee, rest) => (.if_ ge te ee, rest)
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_PEsfx`: the optional `handle`/`|`
continuation of a match arm. -/
def ptreePEsfxHOL :
    Mlptree → Option (Bool × List (AstHOL.Pat × AstHOL.Exp))
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nPEsfx then none
    else
      match args with
      | [] => some (false, [])
      | [handlebarTok, pesPt] =>
        (if tokcheckHOL handlebarTok .handleT then
          (ptreePEsHOL pesPt).map fun pes => (true, pes)
        else none) <|>
        (if tokcheckHOL handlebarTok .barT then
          (ptreePEsHOL pesPt).map fun pes => (false, pes)
        else none)
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Expr_def`'s `ptree_Eseq`: the `;`-separated expression
sequence. -/
def ptreeEseqHOL : Mlptree → Option (List AstHOL.Exp)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nEseq then none
    else
      match args with
      | [single] => (ptreeExprHOL .nE single).map fun e => [e]
      | [ePt, semi, seqPt] =>
        if tokcheckHOL semi .semicolonT then
          (ptreeExprHOL .nE ePt).bind fun e =>
            (ptreeEseqHOL seqPt).map fun seq => e :: seq
        else none
      | _ => none
termination_by ptree => sizeOf ptree

end

/-- Original `ptree_SpecLine_def`: one signature specification line. HOL's
payload constructors are commented out in the source, so the result is
`Option Unit`. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_SpecLine_def"]
def ptreeSpecLineHOL : Mlptree → Option Unit
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nSpecLine then none
    else
      match args with
      | [tdPt] => (ptreeTypeDecHOL tdPt).map fun _ => ()
      | [exntok, dconPt] =>
        if tokcheckHOL exntok .exceptionT then
          (ptreeDconstructorHOL dconPt).map fun _ => ()
        else none
      | [typetok, tynmPt, opteqnPt] =>
        if tokcheckHOL typetok .typeT then
          (ptreeTypeNameHOL tynmPt).bind fun _ =>
            (ptreeOptTypEqnHOL opteqnPt).map fun _ => ()
        else none
      | [valtok, vnamePt, coltok, typePt] =>
        if tokchecklHOL [valtok, coltok] [.valT, .colonT] then
          (ptreeVHOL vnamePt).bind fun _ =>
            (ptreeTypeHOL .nType typePt).map fun _ => ()
        else none
      | _ => none

/-- Original `ptree_SpeclineList_def`: the `;`-separated list of specification
lines. Its payload is also commented out in the source, so it returns
`Option Unit`. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_SpeclineList_def"]
def ptreeSpeclineListHOL : Mlptree → Option Unit
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nSpecLineList then none
    else
      match args with
      | [] => some ()
      | [slPt, sllPt] =>
        if tokcheckHOL slPt .semicolonT then ptreeSpeclineListHOL sllPt
        else
          (ptreeSpecLineHOL slPt).bind fun _ =>
            (ptreeSpeclineListHOL sllPt).map fun _ => ()
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_SignatureValue_def`: the signature value of a structure. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_SignatureValue_def"]
def ptreeSignatureValueHOL : Mlptree → Option Unit
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nSignatureValue then none
    else
      match args with
      | [sigtok, sllPt, endtok] =>
        if tokchecklHOL [sigtok, endtok] [.sigT, .endT] then
          ptreeSpeclineListHOL sllPt
        else none
      | _ => none

mutual

/-- Original `ptree_Decl_def`'s `ptree_Decl`: one top-level declaration. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_Decl_def"]
def ptreeDeclHOL : Mlptree → Option AstHOL.Dec
  | .leaf _ => none
  | .node (rule, declLoc) args =>
    if rule ≠ .inl .nDecl then none
    else
      match args with
      | [dt] =>
        ((ptreeTypeDecHOL dt).map fun tydec => .dtype declLoc tydec) <|>
          (ptreeTypeAbbrevDecHOL dt) <|>
          (ptreeStructureHOL dt)
      | [funtok, fdecls] =>
        (if tokcheckHOL funtok .funT then
          (ptreeAndFDeclsHOL fdecls).map fun fdecs => .dletrec declLoc fdecs
        else none) <|>
        (if tokcheckHOL funtok .exceptionT then
          (ptreeDconstructorHOL fdecls).map fun (enm, etys) => .dexn declLoc enm etys
        else none)
      | [valtok, patPt, eqtok, ePt] =>
        if tokchecklHOL [valtok, eqtok] [.valT, .equalsT] then
          (ptreePatternHOL .nPattern patPt).bind fun pat =>
            (ptreeExprHOL .nE ePt).map fun e => .dlet declLoc pat e
        else none
      | [localtok, decls1Pt, intok, decls2Pt, endtok] =>
        if tokchecklHOL [localtok, intok, endtok] [.localT, .inT, .endT] then
          (ptreeDeclsHOL decls1Pt).bind fun decls1 =>
            (ptreeDeclsHOL decls2Pt).map fun decls2 => .dlocal decls1 decls2
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Decl_def`'s `ptree_Decls`: the `;`-separated declaration
list. -/
def ptreeDeclsHOL : Mlptree → Option (List AstHOL.Dec)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nDecls then none
    else
      match args with
      | [] => some []
      | [dPt, dsPt] =>
        if tokcheckHOL dPt .semicolonT then ptreeDeclsHOL dsPt
        else
          (ptreeDeclHOL dPt).bind fun d =>
            (ptreeDeclsHOL dsPt).map fun ds => d :: ds
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_Decl_def`'s `ptree_Structure`: a structure declaration. The
optional signature ascription is checked for success but its value is not used,
matching HOL's commented-out `asc` field. -/
def ptreeStructureHOL : Mlptree → Option AstHOL.Dec
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nStructure then none
    else
      match args with
      | [structuretok, snamePt, ascOpt, eqtok, structtok, dsPt, endtok] =>
        if tokchecklHOL [structtok, structuretok, eqtok, endtok]
            [.structT, .structureT, .equalsT, .endT] then
          (ptreeStructNameHOL snamePt).bind fun sname =>
            (match ascOpt with
              | .leaf _ => none
              | .node (rule', _) inner =>
                if rule' ≠ .inl .nOptionalSignatureAscription then none
                else
                  match inner with
                  | [] => some none
                  | [sealtok, sigPt] =>
                    if tokcheckHOL sealtok .sealT then
                      (ptreeSignatureValueHOL sigPt).map fun sigv => some sigv
                    else none
                  | _ => none) >>= fun _asc =>
              (ptreeDeclsHOL dsPt).map fun ds => .dmod sname ds
        else none
      | _ => none
termination_by ptree => sizeOf ptree

end

mutual

/-- Original `ptree_TopLevelDecs_def`'s `ptree_TopLevelDecs`: the whole program,
where a trailing expression becomes a `val it = e` declaration. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "ptree_TopLevelDecs_def"]
def ptreeTopLevelDecsHOL :
    Mlptree → Option (List AstHOL.Dec)
  | .leaf _ => none
  | .node (rule, nodeLoc) args =>
    if rule ≠ .inl .nTopLevelDecs then none
    else
      match args with
      | [] => some []
      | [tdPt, tdsPt] =>
        if tokcheckHOL tdPt .semicolonT then ptreeTopLevelDecsHOL tdsPt
        else
          (ptreeDeclHOL tdPt).bind fun td =>
            (ptreeNonETopLevelDecsHOL tdsPt).map fun tds => td :: tds
      | [ePt, semitok, tdsPt] =>
        if tokcheckHOL semitok .semicolonT then
          (ptreeExprHOL .nE ePt).bind fun e =>
            (ptreeTopLevelDecsHOL tdsPt).map fun tds =>
              .dlet nodeLoc (.pvar (ofString "it")) e :: tds
        else none
      | _ => none
termination_by ptree => sizeOf ptree

/-- Original `ptree_TopLevelDecs_def`'s `ptree_NonETopLevelDecs`: the remaining
declarations after the first non-expression declaration. -/
def ptreeNonETopLevelDecsHOL :
    Mlptree → Option (List AstHOL.Dec)
  | .leaf _ => none
  | .node (rule, _) args =>
    if rule ≠ .inl .nNonETopLevelDecs then none
    else
      match args with
      | [] => some []
      | [pt1, pt2] =>
        if tokcheckHOL pt1 .semicolonT then ptreeTopLevelDecsHOL pt2
        else
          (ptreeDeclHOL pt1).bind fun td =>
            (ptreeNonETopLevelDecsHOL pt2).map fun tds => td :: tds
      | _ => none
termination_by ptree => sizeOf ptree

end

end Flapjack.CakeParser.PtreeConversion.Exact
