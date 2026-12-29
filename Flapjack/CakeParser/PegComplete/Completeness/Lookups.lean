module

public import Flapjack.CakeParser.PegComplete.Completeness.Basic
public import Flapjack.Misc.FiniteMapApply

@[expose] public section

/-! Shared `cmlG` rule-fapplication equations for the completeness cases.  HOL's
`cmlG_applied` bundle is replaced by one `holFapply` equation per nonterminal,
proved by kernel reduction of the reviewed rule table. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Grammar Flapjack.Basis.Pure.MlString
open Flapjack.CakeParser.Grammar

macro "cmlGFapply" name:ident " : " key:ident " => " pred:term : command =>
  `(command|
    theorem $name : holFapply cmlG.rules (mkNT .$key) = $pred := by
      apply holFapply_of_lookup
      simp only [cmlG, HolFiniteMapExact.lookup_updateListEq,
        HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
        FUPDATE_HOL, mkNT]
      simp)

cmlGFapply cmlG_fapply_NonETopLevelDecs : nNonETopLevelDecs =>
  (fun rhs => rhs = [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] ∨
    rhs = [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨ rhs = [])

cmlGFapply cmlG_fapply_TopLevelDecs : nTopLevelDecs =>
  (fun rhs => rhs = [.nt (mkNT .nE), .tok .semicolonT,
      .nt (mkNT .nTopLevelDecs)] ∨
    rhs = [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] ∨
    rhs = [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨ rhs = [])

cmlGFapply cmlG_fapply_Structure : nStructure =>
  (fun rhs => rhs = [.tok .structureT, .nt (mkNT .nStructName),
    .nt (mkNT .nOptionalSignatureAscription), .tok .equalsT, .tok .structT,
    .nt (mkNT .nDecls), .tok .endT])

cmlGFapply cmlG_fapply_Decls : nDecls =>
  (fun rhs => rhs = [.nt (mkNT .nDecl), .nt (mkNT .nDecls)] ∨
    rhs = [.tok .semicolonT, .nt (mkNT .nDecls)] ∨ rhs = [])

cmlGFapply cmlG_fapply_Decl : nDecl =>
  (fun rhs => rhs = [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT,
      .nt (mkNT .nE)] ∨
    rhs = [.tok .funT, .nt (mkNT .nAndFDecls)] ∨
    rhs = [.nt (mkNT .nTypeDec)] ∨
    rhs = [.tok .exceptionT, .nt (mkNT .nDconstructor)] ∨
    rhs = [.nt (mkNT .nTypeAbbrevDec)] ∨
    rhs = [.tok .localT, .nt (mkNT .nDecls), .tok .inT, .nt (mkNT .nDecls),
      .tok .endT] ∨
    rhs = [.nt (mkNT .nStructure)])

cmlGFapply cmlG_fapply_OptionalSignatureAscription : nOptionalSignatureAscription =>
  (fun rhs => rhs = [.tok .sealT, .nt (mkNT .nSignatureValue)] ∨ rhs = [])

cmlGFapply cmlG_fapply_SignatureValue : nSignatureValue =>
  (fun rhs => rhs = [.tok .sigT, .nt (mkNT .nSpecLineList), .tok .endT])

cmlGFapply cmlG_fapply_SpecLineList : nSpecLineList =>
  (fun rhs => rhs = [.nt (mkNT .nSpecLine), .nt (mkNT .nSpecLineList)] ∨
    rhs = [.tok .semicolonT, .nt (mkNT .nSpecLineList)] ∨ rhs = [])

cmlGFapply cmlG_fapply_OptTypEqn : nOptTypEqn =>
  (fun rhs => rhs = [.tok .equalsT, .nt (mkNT .nType)] ∨ rhs = [])

cmlGFapply cmlG_fapply_SpecLine : nSpecLine =>
  (fun rhs => rhs = [.tok .valT, .nt (mkNT .nV), .tok .colonT,
      .nt (mkNT .nType)] ∨
    rhs = [.tok .typeT, .nt (mkNT .nTypeName), .nt (mkNT .nOptTypEqn)] ∨
    rhs = [.tok .exceptionT, .nt (mkNT .nDconstructor)] ∨
    rhs = [.nt (mkNT .nTypeDec)])

cmlGFapply cmlG_fapply_StructName : nStructName =>
  (fun rhs => ∃ s, s ≠ (ofString "") ∧ rhs = [.tok (.alphaT s)])

cmlGFapply cmlG_fapply_PEs : nPEs =>
  (fun rhs => rhs = [.nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nPE)])

cmlGFapply cmlG_fapply_PEsfx : nPEsfx =>
  (fun rhs => rhs = [] ∨ rhs = [.tok .handleT, .nt (mkNT .nPEs)] ∨
    rhs = [.tok .barT, .nt (mkNT .nPEs)])

cmlGFapply cmlG_fapply_PE : nPE =>
  (fun rhs => rhs = [.tok .caseT, .nt (mkNT .nE), .tok .ofT,
        .nt (mkNT .nPEs)] ∨
    rhs = [.tok .ifT, .nt (mkNT .nE), .tok .thenT, .nt (mkNT .nE),
      .tok .elseT, .nt (mkNT .nPE)] ∨
    rhs = [.tok .fnT, .nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nE)] ∨
    rhs = [.tok .raiseT, .nt (mkNT .nPE)] ∨
    rhs = [.nt (mkNT .nElogicOR), .nt (mkNT .nPEsfx)])

cmlGFapply cmlG_fapply_PbaseList1 : nPbaseList1 =>
  (fun rhs => rhs = [.nt (mkNT .nPbase)] ∨
    rhs = [.nt (mkNT .nPbase), .nt (mkNT .nPbaseList1)])

cmlGFapply cmlG_fapply_PatternList : nPatternList =>
  (fun rhs => rhs = [.nt (mkNT .nPattern)] ∨
    rhs = [.nt (mkNT .nPattern), .tok .commaT, .nt (mkNT .nPatternList)])

cmlGFapply cmlG_fapply_Ptuple : nPtuple =>
  (fun rhs => rhs = [.tok .lparT, .tok .rparT] ∨
    rhs = [.tok .lparT, .nt (mkNT .nPatternList), .tok .rparT])

cmlGFapply cmlG_fapply_Pattern : nPattern =>
  (fun rhs => rhs = [.nt (mkNT .nPas)] ∨
    rhs = [.nt (mkNT .nPas), .tok .colonT, .nt (mkNT .nType)])

cmlGFapply cmlG_fapply_Pas : nPas =>
  (fun rhs => rhs = [.nt (mkNT .nV), .tok .asT, .nt (mkNT .nPcons)] ∨
    rhs = [.nt (mkNT .nPcons)])

cmlGFapply cmlG_fapply_Pcons : nPcons =>
  (fun rhs => rhs = [.nt (mkNT .nPapp), .tok (.symbolT (ofString "::")),
      .nt (mkNT .nPcons)] ∨
    rhs = [.nt (mkNT .nPapp)])

cmlGFapply cmlG_fapply_Papp : nPapp =>
  (fun rhs => rhs = [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)] ∨
    rhs = [.nt (mkNT .nPbase)])

cmlGFapply cmlG_fapply_PConApp : nPConApp =>
  (fun rhs => rhs = [.nt (mkNT .nConstructorName)] ∨
    rhs = [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)])

cmlGFapply cmlG_fapply_Pbase : nPbase =>
  (fun rhs => rhs = [.nt (mkNT .nV)] ∨
    rhs = [.nt (mkNT .nConstructorName)] ∨
    (∃ i, rhs = [.tok (.intT i)]) ∨
    (∃ m, rhs = [.tok (.stringT m)]) ∨
    (∃ c, rhs = [.tok (.charT c)]) ∨
    rhs = [.nt (mkNT .nPtuple)] ∨
    rhs = [.tok .underbarT] ∨
    rhs = [.tok .lbrackT, .tok .rbrackT] ∨
    rhs = [.tok .lbrackT, .nt (mkNT .nPatternList), .tok .rbrackT] ∨
    rhs = [.tok .opT, .nt (mkNT .nOpID)])

cmlGFapply cmlG_fapply_LetDecs : nLetDecs =>
  (fun rhs => rhs = [.nt (mkNT .nLetDec), .nt (mkNT .nLetDecs)] ∨
    rhs = [.tok .semicolonT, .nt (mkNT .nLetDecs)] ∨ rhs = [])

cmlGFapply cmlG_fapply_LetDec : nLetDec =>
  (fun rhs => rhs = [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT,
      .nt (mkNT .nE)] ∨
    rhs = [.tok .funT, .nt (mkNT .nAndFDecls)])

cmlGFapply cmlG_fapply_AndFDecls : nAndFDecls =>
  (fun rhs => rhs = [.nt (mkNT .nFDecl)] ∨
    rhs = [.nt (mkNT .nAndFDecls), .tok .andT, .nt (mkNT .nFDecl)])

cmlGFapply cmlG_fapply_FDecl : nFDecl =>
  (fun rhs => rhs = [.nt (mkNT .nV), .nt (mkNT .nPbaseList1),
    .tok .equalsT, .nt (mkNT .nE)])

cmlGFapply cmlG_fapply_E : nE =>
  (fun rhs => rhs = [.tok .ifT, .nt (mkNT .nE), .tok .thenT,
      .nt (mkNT .nE), .tok .elseT, .nt (mkNT .nE)] ∨
    rhs = [.tok .caseT, .nt (mkNT .nE), .tok .ofT, .nt (mkNT .nPEs)] ∨
    rhs = [.tok .fnT, .nt (mkNT .nPattern), .tok .darrowT,
      .nt (mkNT .nE)] ∨
    rhs = [.tok .raiseT, .nt (mkNT .nE)] ∨ rhs = [.nt (mkNT .nEhandle)])

cmlGFapply cmlG_fapply_Ehandle : nEhandle =>
  (fun rhs => rhs = [.nt (mkNT .nElogicOR)] ∨
    rhs = [.nt (mkNT .nElogicOR), .tok .handleT, .nt (mkNT .nPEs)])

cmlGFapply cmlG_fapply_ElogicOR : nElogicOR =>
  (fun rhs => rhs = [.nt (mkNT .nElogicOR), .tok .orelseT,
      .nt (mkNT .nElogicAND)] ∨
    rhs = [.nt (mkNT .nElogicAND)])

cmlGFapply cmlG_fapply_ElogicAND : nElogicAND =>
  (fun rhs => rhs = [.nt (mkNT .nElogicAND), .tok .andalsoT,
      .nt (mkNT .nEtyped)] ∨
    rhs = [.nt (mkNT .nEtyped)])

cmlGFapply cmlG_fapply_Etyped : nEtyped =>
  (fun rhs => rhs = [.nt (mkNT .nEbefore)] ∨
    rhs = [.nt (mkNT .nEbefore), .tok .colonT, .nt (mkNT .nType)])

cmlGFapply cmlG_fapply_Ebefore : nEbefore =>
  (fun rhs => rhs = [.nt (mkNT .nEbefore),
      .tok (.alphaT (ofString "before")), .nt (mkNT .nEcomp)] ∨
    rhs = [.nt (mkNT .nEcomp)])

cmlGFapply cmlG_fapply_Ecomp : nEcomp =>
  (fun rhs => rhs = [.nt (mkNT .nEcomp), .nt (mkNT .nCompOps),
      .nt (mkNT .nErel)] ∨
    rhs = [.nt (mkNT .nErel)])

cmlGFapply cmlG_fapply_Erel : nErel =>
  (fun rhs => rhs = [.nt (mkNT .nErel), .nt (mkNT .nRelOps),
      .nt (mkNT .nElistop)] ∨
    rhs = [.nt (mkNT .nElistop)])

cmlGFapply cmlG_fapply_Elistop : nElistop =>
  (fun rhs => rhs = [.nt (mkNT .nEadd), .nt (mkNT .nListOps),
      .nt (mkNT .nElistop)] ∨
    rhs = [.nt (mkNT .nEadd)])

cmlGFapply cmlG_fapply_Eadd : nEadd =>
  (fun rhs => rhs = [.nt (mkNT .nEadd), .nt (mkNT .nAddOps),
      .nt (mkNT .nEmult)] ∨
    rhs = [.nt (mkNT .nEmult)])

cmlGFapply cmlG_fapply_Emult : nEmult =>
  (fun rhs => rhs = [.nt (mkNT .nEmult), .nt (mkNT .nMultOps),
      .nt (mkNT .nEapp)] ∨
    rhs = [.nt (mkNT .nEapp)])

cmlGFapply cmlG_fapply_ListOps : nListOps =>
  (fun rhs => ∃ s, validListSym (MlString.explode s) = true ∧
    rhs = [.tok (.symbolT s)])

cmlGFapply cmlG_fapply_CompOps : nCompOps =>
  (fun rhs => rhs = [.tok (.alphaT (ofString "o"))] ∨
    rhs = [.tok (.symbolT (ofString ":="))])

cmlGFapply cmlG_fapply_RelOps : nRelOps =>
  (fun rhs => (∃ s, validRelSym (MlString.explode s) = true ∧
      rhs = [.tok (.symbolT s)]) ∨
    rhs = [.tok .equalsT])

cmlGFapply cmlG_fapply_AddOps : nAddOps =>
  (fun rhs => ∃ s, validAddSym (MlString.explode s) = true ∧
    rhs = [.tok (.symbolT s)])

cmlGFapply cmlG_fapply_MultOps : nMultOps =>
  (fun rhs => rhs = [.tok (.alphaT (ofString "div"))] ∨
    rhs = [.tok (.alphaT (ofString "mod"))] ∨
    rhs = [.tok .starT] ∨
    (∃ s, validMultSym (MlString.explode s) = true ∧
      rhs = [.tok (.symbolT s)]))

cmlGFapply cmlG_fapply_Eapp : nEapp =>
  (fun rhs => rhs = [.nt (mkNT .nEapp), .nt (mkNT .nEbase)] ∨
    rhs = [.nt (mkNT .nEbase)])

cmlGFapply cmlG_fapply_Elist1 : nElist1 =>
  (fun rhs => rhs = [.nt (mkNT .nE)] ∨
    rhs = [.nt (mkNT .nE), .tok .commaT, .nt (mkNT .nElist1)])

cmlGFapply cmlG_fapply_Elist2 : nElist2 =>
  (fun rhs => rhs = [.nt (mkNT .nE), .tok .commaT, .nt (mkNT .nElist1)])

cmlGFapply cmlG_fapply_Etuple : nEtuple =>
  (fun rhs => rhs = [.tok .lparT, .nt (mkNT .nElist2), .tok .rparT])

cmlGFapply cmlG_fapply_Eseq : nEseq =>
  (fun rhs => rhs = [.nt (mkNT .nE), .tok .semicolonT,
      .nt (mkNT .nEseq)] ∨
    rhs = [.nt (mkNT .nE)])

cmlGFapply cmlG_fapply_Ebase : nEbase =>
  (fun rhs => rhs = [.tok .lparT, .nt (mkNT .nEseq), .tok .rparT] ∨
    rhs = [.nt (mkNT .nEtuple)] ∨
    rhs = [.tok .lparT, .tok .rparT] ∨
    rhs = [.nt (mkNT .nFQV)] ∨
    rhs = [.nt (mkNT .nConstructorName)] ∨
    rhs = [.nt (mkNT .nEliteral)] ∨
    rhs = [.tok .letT, .nt (mkNT .nLetDecs), .tok .inT,
      .nt (mkNT .nEseq), .tok .endT] ∨
    rhs = [.tok .lbrackT, .tok .rbrackT] ∨
    rhs = [.tok .lbrackT, .nt (mkNT .nElist1), .tok .rbrackT] ∨
    rhs = [.tok .opT, .nt (mkNT .nOpID)])

cmlGFapply cmlG_fapply_Eliteral : nEliteral =>
  (fun rhs => (∃ i, rhs = [.tok (.intT i)]) ∨
    (∃ c, rhs = [.tok (.charT c)]) ∨
    (∃ m, rhs = [.tok (.stringT m)]) ∨
    (∃ n, rhs = [.tok (.wordT n)]) ∨
    (∃ m, rhs = [.tok (.ffiT m)]))

cmlGFapply cmlG_fapply_OpID : nOpID =>
  (fun rhs => (∃ str s, s ≠ (ofString "") ∧
      rhs = [.tok (.longidT str s)]) ∨
    (∃ s, s ≠ (ofString "") ∧ rhs = [.tok (.alphaT s)]) ∨
    (∃ s, s ≠ (ofString "") ∧ rhs = [.tok (.symbolT s)]) ∨
    rhs = [.tok .starT] ∨ rhs = [.tok .equalsT])

cmlGFapply cmlG_fapply_FQV : nFQV =>
  (fun rhs => rhs = [.nt (mkNT .nV)] ∨
    (∃ str s, s ≠ (ofString "") ∧
      (isAlphaChar (strsub s 0) = false ∨ isUpperChar (strsub s 0) = false) ∧
      rhs = [.tok (.longidT str s)]))

cmlGFapply cmlG_fapply_V : nV =>
  (fun rhs => (∃ s, s ∉ ({(ofString "before"), (ofString "div"),
        (ofString "mod"), (ofString "o")} : Set MlString) ∧
      s ≠ (ofString "") ∧ isUpperChar (strsub s 0) = false ∧
      rhs = [.tok (.alphaT s)]) ∨
    (∃ s, validPrefixSym (MlString.explode s) = true ∧
      rhs = [.tok (.symbolT s)]))

cmlGFapply cmlG_fapply_ConstructorName : nConstructorName =>
  (fun rhs => rhs = [.nt (mkNT .nUQConstructorName)] ∨
    (∃ str s, s ≠ (ofString "") ∧
      isAlphaChar (strsub s 0) = true ∧
      isUpperChar (strsub s 0) = true ∧
      rhs = [.tok (.longidT str s)]))

cmlGFapply cmlG_fapply_UQConstructorName : nUQConstructorName =>
  (fun rhs => ∃ s, s ≠ (ofString "") ∧ isUpperChar (strsub s 0) = true ∧
    rhs = [.tok (.alphaT s)])

cmlGFapply cmlG_fapply_TypeAbbrevDec : nTypeAbbrevDec =>
  (fun rhs => rhs = [.tok .typeT, .nt (mkNT .nTypeName), .tok .equalsT,
    .nt (mkNT .nType)])

cmlGFapply cmlG_fapply_TypeDec : nTypeDec =>
  (fun rhs => rhs = [.tok .datatypeT, .nt (mkNT .nDtypeDecls)])

cmlGFapply cmlG_fapply_DtypeDecls : nDtypeDecls =>
  (fun rhs => rhs = [.nt (mkNT .nDtypeDecl)] ∨
    rhs = [.nt (mkNT .nDtypeDecls), .tok .andT, .nt (mkNT .nDtypeDecl)])

cmlGFapply cmlG_fapply_DtypeDecl : nDtypeDecl =>
  (fun rhs => rhs = [.nt (mkNT .nTypeName), .tok .equalsT,
    .nt (mkNT .nDtypeCons)])

cmlGFapply cmlG_fapply_DtypeCons : nDtypeCons =>
  (fun rhs => rhs = [.nt (mkNT .nDconstructor)] ∨
    rhs = [.nt (mkNT .nDtypeCons), .tok .barT, .nt (mkNT .nDconstructor)])

cmlGFapply cmlG_fapply_Dconstructor : nDconstructor =>
  (fun rhs => rhs = [.nt (mkNT .nUQConstructorName), .nt (mkNT .nTbaseList)])

cmlGFapply cmlG_fapply_TyVarList : nTyVarList =>
  (fun rhs => rhs = [.nt (mkNT .nTyvarN)] ∨
    rhs = [.nt (mkNT .nTyVarList), .tok .commaT, .nt (mkNT .nTyvarN)])

cmlGFapply cmlG_fapply_TypeName : nTypeName =>
  (fun rhs => rhs = [.nt (mkNT .nUQTyOp)] ∨
    rhs = [.tok .lparT, .nt (mkNT .nTyVarList), .tok .rparT,
      .nt (mkNT .nUQTyOp)] ∨
    (∃ m, rhs = [.tok (.tyvarT m), .nt (mkNT .nUQTyOp)]))

cmlGFapply cmlG_fapply_PTbase : nPTbase =>
  (fun rhs => (∃ m, rhs = [.tok (.tyvarT m)]) ∨
    rhs = [.nt (mkNT .nTyOp)] ∨
    rhs = [.tok .lparT, .nt (mkNT .nType), .tok .rparT])

cmlGFapply cmlG_fapply_TbaseList : nTbaseList =>
  (fun rhs => rhs = [] ∨ rhs = [.nt (mkNT .nPTbase), .nt (mkNT .nTbaseList)])

cmlGFapply cmlG_fapply_Type : nType =>
  (fun rhs => rhs = [.nt (mkNT .nPType)] ∨
    rhs = [.nt (mkNT .nPType), .tok .arrowT, .nt (mkNT .nType)])

cmlGFapply cmlG_fapply_PType : nPType =>
  (fun rhs => rhs = [.nt (mkNT .nDType), .tok .starT, .nt (mkNT .nPType)] ∨
    rhs = [.nt (mkNT .nDType)])

cmlGFapply cmlG_fapply_DType : nDType =>
  (fun rhs => rhs = [.nt (mkNT .nDType), .nt (mkNT .nTyOp)] ∨
    rhs = [.nt (mkNT .nTbase)])

cmlGFapply cmlG_fapply_Tbase : nTbase =>
  (fun rhs => (∃ m, rhs = [.tok (.tyvarT m)]) ∨
    rhs = [.nt (mkNT .nTyOp)] ∨
    rhs = [.tok .lparT, .nt (mkNT .nTypeList2), .tok .rparT,
      .nt (mkNT .nTyOp)] ∨
    rhs = [.tok .lparT, .nt (mkNT .nType), .tok .rparT])

cmlGFapply cmlG_fapply_TypeList2 : nTypeList2 =>
  (fun rhs => rhs = [.nt (mkNT .nType), .tok .commaT,
    .nt (mkNT .nTypeList1)])

cmlGFapply cmlG_fapply_TypeList1 : nTypeList1 =>
  (fun rhs => rhs = [.nt (mkNT .nType)] ∨
    rhs = [.nt (mkNT .nType), .tok .commaT, .nt (mkNT .nTypeList1)])

cmlGFapply cmlG_fapply_TyOp : nTyOp =>
  (fun rhs => rhs = [.nt (mkNT .nUQTyOp)] ∨
    (∃ p m, rhs = [.tok (.longidT p m)]))

cmlGFapply cmlG_fapply_TyvarN : nTyvarN =>
  (fun rhs => ∃ m, rhs = [.tok (.tyvarT m)])

cmlGFapply cmlG_fapply_UQTyOp : nUQTyOp =>
  (fun rhs => (∃ m, rhs = [.tok (.alphaT m)]) ∨
    (∃ m, rhs = [.tok (.symbolT m)]))

end Flapjack.CakeParser
