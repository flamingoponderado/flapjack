(* Typed captures for the tokenUtils token destructors and the
   cmlPtreeConversion helper definitions used by the exact CakeParser
   parsetree ports (task 160). *)
load "preamble";
load "tokenUtilsTheory";
load "cmlPtreeConversionTheory";
open HolKernel Parse boolLib bossLib;
open preamble tokenUtilsTheory cmlPtreeConversionTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

fun dt_label label name =
  let
    val ty = mk_type (name, [])
    val cs = TypeBase.constructors_of ty
  in
    print (label ^ "=");
    print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c
      in n ^ ":" ^ type_to_string t end) cs));
    print "\n"
  end;

val _ = dt_label "PCstate0_typed" "PCstate0";
val _ = show "empty_PCstate0_def_typed" cmlPtreeConversionTheory.empty_PCstate0_def;
val _ = show "mpushPC_scope_def_typed" cmlPtreeConversionTheory.mpushPC_scope_def;
val _ = show "fixity_lookup_def_typed" cmlPtreeConversionTheory.fixity_lookup_def;
val _ = show "mfixity_lookup_def_typed" cmlPtreeConversionTheory.mfixity_lookup_def;
val _ = show "mFUPD_HD_def_typed" cmlPtreeConversionTheory.mFUPD_HD_def;
val _ = show "msetfix_def_typed" cmlPtreeConversionTheory.msetfix_def;
val _ = show "mpop_anonscope_def_typed" cmlPtreeConversionTheory.mpop_anonscope_def;
val _ = show "mpop_namedscope_def_typed" cmlPtreeConversionTheory.mpop_namedscope_def;
val _ = show "ptree_linfix_def_typed" cmlPtreeConversionTheory.ptree_linfix_def;
val _ = show "Eseq_encode_def_typed" cmlPtreeConversionTheory.Eseq_encode_def;
val _ = show "ptree_Type_def_typed" cmlPtreeConversionTheory.ptree_Type_def;
val _ = show "ptree_TypeName_def_typed" cmlPtreeConversionTheory.ptree_TypeName_def;
val _ = show "ptree_PTbase_def_typed" cmlPtreeConversionTheory.ptree_PTbase_def;
val _ = show "ptree_TbaseList_def_typed" cmlPtreeConversionTheory.ptree_TbaseList_def;
val _ = show "ptree_Dconstructor_def_typed" cmlPtreeConversionTheory.ptree_Dconstructor_def;
val _ = show "ptree_DtypeDecl_def_typed" cmlPtreeConversionTheory.ptree_DtypeDecl_def;
val _ = show "ptree_TypeDec_def_typed" cmlPtreeConversionTheory.ptree_TypeDec_def;
val _ = show "ptree_TypeAbbrevDec_def_typed" cmlPtreeConversionTheory.ptree_TypeAbbrevDec_def;
val _ = show "ptree_OptTypEqn_def_typed" cmlPtreeConversionTheory.ptree_OptTypEqn_def;
val _ = show "EtoPat_def_typed" cmlPtreeConversionTheory.EtoPat_def;
val _ = show "Papply_def_typed" cmlPtreeConversionTheory.Papply_def;
val _ = show "maybe_handleRef_def_typed" cmlPtreeConversionTheory.maybe_handleRef_def;
val _ = show "ptree_Pattern_def_typed" cmlPtreeConversionTheory.ptree_Pattern_def;
val _ = show "ptree_PbaseList1_def_typed" cmlPtreeConversionTheory.ptree_PbaseList1_def;
val _ = show "ptree_Expr_def_typed" cmlPtreeConversionTheory.ptree_Expr_def;
val _ = show "ptree_SpecLine_def_typed" cmlPtreeConversionTheory.ptree_SpecLine_def;
val _ = show "ptree_SpeclineList_def_typed" cmlPtreeConversionTheory.ptree_SpeclineList_def;
val _ = show "ptree_SignatureValue_def_typed" cmlPtreeConversionTheory.ptree_SignatureValue_def;
val _ = show "ptree_Decl_def_typed" cmlPtreeConversionTheory.ptree_Decl_def;
val _ = show "ptree_TopLevelDecs_def_typed" cmlPtreeConversionTheory.ptree_TopLevelDecs_def;

val _ = show "destTOK_def_typed" tokenUtilsTheory.destTOK_def;
val _ = show "destLongidT_def_typed" tokenUtilsTheory.destLongidT_def;
val _ = show "destTyvarPT_def_typed" tokenUtilsTheory.destTyvarPT_def;
val _ = show "destAlphaT_def_typed" tokenUtilsTheory.destAlphaT_def;
val _ = show "destSymbolT_def_typed" tokenUtilsTheory.destSymbolT_def;
val _ = show "destIntT_def_typed" tokenUtilsTheory.destIntT_def;
val _ = show "destCharT_def_typed" tokenUtilsTheory.destCharT_def;
val _ = show "destStringT_def_typed" tokenUtilsTheory.destStringT_def;
val _ = show "destWordT_def_typed" tokenUtilsTheory.destWordT_def;
val _ = show "destFFIT_def_typed" tokenUtilsTheory.destFFIT_def;
val _ = show "isLower_def_typed" stringTheory.isLower_def;
val _ = show "isUpper_def_typed" stringTheory.isUpper_def;
val _ = show "isAlpha_def_typed" stringTheory.isAlpha_def;
val _ = show "isPrint_def_typed" stringTheory.isPrint_def;
val _ = show "isGraph_def_typed" stringTheory.isGraph_def;
val _ = show "isPunct_def_typed" stringTheory.isPunct_def;
val _ = show "isAscii_def_typed" stringTheory.isAscii_def;
val _ = show "isCntrl_def_typed" stringTheory.isCntrl_def;
val _ = show "isAlphaNum_isPrint_typed" stringTheory.isAlphaNum_isPrint;
val _ = show "isHexDigit_isAlphaNum_typed" stringTheory.isHexDigit_isAlphaNum;
val _ = show "isHexDigit_isPrint_typed" stringTheory.isHexDigit_isPrint;
val _ = show "toLower_def_typed" stringTheory.toLower_def;
val _ = show "toUpper_def_typed" stringTheory.toUpper_def;
val _ = show "ORD_11_typed" stringTheory.ORD_11;
val _ = show "CHR_11_typed" stringTheory.CHR_11;
val _ = show "ORD_ONTO_typed" stringTheory.ORD_ONTO;
val _ = show "CHR_ONTO_typed" stringTheory.CHR_ONTO;
val _ = show "CHR_ORD_typed" stringTheory.CHR_ORD;
val _ = show "ORD_CHR_typed" stringTheory.ORD_CHR;
val _ = show "ORD_CHR_RWT_typed" stringTheory.ORD_CHR_RWT;
val _ = show "ORD_BOUND_typed" stringTheory.ORD_BOUND;
val _ = show "CHAR_EQ_THM_typed" stringTheory.CHAR_EQ_THM;
val _ = show "TOKENS_NIL_typed" stringTheory.TOKENS_NIL;
val _ = show "TOKENS_FRONT_typed" stringTheory.TOKENS_FRONT;
val _ = show "TOKENS_APPEND_typed" stringTheory.TOKENS_APPEND;
val _ = show "char_nchotomy_typed" stringTheory.char_nchotomy;
val _ = show "ranged_char_nchotomy_typed" stringTheory.ranged_char_nchotomy;
val _ = show "RC_char_lt_typed" stringTheory.RC_char_lt;
val _ = show "WF_char_lt_typed" stringTheory.WF_char_lt;
val _ = show "CHAR_INDUCT_THM_typed" stringTheory.CHAR_INDUCT_THM;
val _ = show "char_size_def_typed" stringTheory.char_size_def;
val _ = show "oHD_def_typed" listTheory.oHD_def;
val _ = show "ifM_def_typed" cmlPtreeConversionTheory.ifM_def;
val _ = show "tokcheckl_def_typed" cmlPtreeConversionTheory.tokcheckl_def;
val _ = show "singleSymP_def_typed" cmlPtreeConversionTheory.singleSymP_def;
val _ = show "isSymbolicConstructor_def_typed"
  cmlPtreeConversionTheory.isSymbolicConstructor_def;
val _ = show "isConstructor_def_typed" cmlPtreeConversionTheory.isConstructor_def;
val _ = show "detuplify_pmatch_typed" cmlPtreeConversionTheory.detuplify_pmatch;
