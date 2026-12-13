(* Typed source declarations for cmlPtreeConversionPropsScript (task 273): the
   first type-name conversions back to ASTs and their inversion laws. *)
load "cmlPtreeConversionPropsTheory";
open HolKernel Parse boolLib bossLib;
open cmlPtreeConversionPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "user_expressible_tyname_def_typed" "cmlPtreeConversionProps" "user_expressible_tyname_def";
val _ = emitIn "id_to_path_def_typed" "cmlPtreeConversionProps" "id_to_path_def";
val _ = emitIn "tyname_to_AST_def_typed" "cmlPtreeConversionProps" "tyname_to_AST_def";
val _ = emitIn "id_to_path_Long_Short_typed" "cmlPtreeConversionProps" "id_to_path_Long_Short";
val _ = emitIn "tyname_inverted_typed" "cmlPtreeConversionProps" "tyname_inverted";
val _ = emitIn "tyname_validptree_typed" "cmlPtreeConversionProps" "tyname_validptree";
val _ = emitIn "destTyvarPT_tyname_to_AST_typed" "cmlPtreeConversionProps" "destTyvarPT_tyname_to_AST";
val _ = emitIn "user_expressible_type_def_typed" "cmlPtreeConversionProps" "user_expressible_type_def";
val _ = emitIn "type_to_AST_def_typed" "cmlPtreeConversionProps" "type_to_AST_def";
val _ = emitIn "ptree_head_TOK_typed" "cmlPtreeConversionProps" "ptree_head_TOK";
val _ = emitIn "types_inverted_typed" "cmlPtreeConversionProps" "types_inverted";
val _ = emitIn "type_to_AST_injection_typed" "cmlPtreeConversionProps" "type_to_AST_injection";
val _ = emitIn "ptree_Type_surjection_typed" "cmlPtreeConversionProps" "ptree_Type_surjection";
val _ = emitIn "tuplify_OK_typed" "cmlPtreeConversionProps" "tuplify_OK";
val _ = emitIn "UQTyOp_OK_typed" "cmlPtreeConversionProps" "UQTyOp_OK";
val _ = emitIn "TyOp_OK_typed" "cmlPtreeConversionProps" "TyOp_OK";
val _ = emitIn "TyvarN_OK_typed" "cmlPtreeConversionProps" "TyvarN_OK";
val _ = emitIn "TyVarList_OK_typed" "cmlPtreeConversionProps" "TyVarList_OK";
val _ = emitIn "TypeName_OK_typed" "cmlPtreeConversionProps" "TypeName_OK";
val _ = emitIn "Type_OK0_typed" "cmlPtreeConversionProps" "Type_OK0";
val _ = emitIn "V_OK_typed" "cmlPtreeConversionProps" "V_OK";
val _ = emitIn "FQV_OK_typed" "cmlPtreeConversionProps" "FQV_OK";
val _ = emitIn "UQConstructorName_OK_typed" "cmlPtreeConversionProps" "UQConstructorName_OK";
val _ = emitIn "ConstructorName_OK_typed" "cmlPtreeConversionProps" "ConstructorName_OK";
val _ = emitIn "Ops_OK0_typed" "cmlPtreeConversionProps" "Ops_OK0";
val _ = emitIn "OpID_OK_typed" "cmlPtreeConversionProps" "OpID_OK";
val _ = emitIn "Eseq_encode_OK_typed" "cmlPtreeConversionProps" "Eseq_encode_OK";
val _ = emitIn "Eliteral_OK_typed" "cmlPtreeConversionProps" "Eliteral_OK";
val _ = emitIn "StructName_OK_typed" "cmlPtreeConversionProps" "StructName_OK";
val _ = emitIn "Type_OK_typed" "cmlPtreeConversionProps" "Type_OK";
val _ = emitIn "PTbase_OK_typed" "cmlPtreeConversionProps" "PTbase_OK";
val _ = emitIn "TbaseList_OK_typed" "cmlPtreeConversionProps" "TbaseList_OK";
val _ = emitIn "Dconstructor_OK_typed" "cmlPtreeConversionProps" "Dconstructor_OK";
val _ = emitIn "DtypeCons_OK_typed" "cmlPtreeConversionProps" "DtypeCons_OK";
val _ = emitIn "DtypeDecl_OK_typed" "cmlPtreeConversionProps" "DtypeDecl_OK";
val _ = emitIn "DtypeDecls_OK_typed" "cmlPtreeConversionProps" "DtypeDecls_OK";
val _ = emitIn "TypeDec_OK_typed" "cmlPtreeConversionProps" "TypeDec_OK";
val _ = emitIn "TypeAbbrevDec_OK_typed" "cmlPtreeConversionProps" "TypeAbbrevDec_OK";
val _ = emitIn "OptTypEqn_OK_typed" "cmlPtreeConversionProps" "OptTypEqn_OK";
val _ = emitIn "SpecLine_OK_typed" "cmlPtreeConversionProps" "SpecLine_OK";
val _ = emitIn "SpecLineList_OK_typed" "cmlPtreeConversionProps" "SpecLineList_OK";
val _ = emitIn "SignatureValue_OK_typed" "cmlPtreeConversionProps" "SignatureValue_OK";
val _ = emitIn "Decl_OK_typed" "cmlPtreeConversionProps" "Decl_OK";
val _ = emitIn "TopLevelDecs_OK_typed" "cmlPtreeConversionProps" "TopLevelDecs_OK";
val _ = emitIn "Pattern_OK0_typed" "cmlPtreeConversionProps" "Pattern_OK0";
val _ = emitIn "Pattern_OK_typed" "cmlPtreeConversionProps" "Pattern_OK";
val _ = emitIn "PbaseList1_OK_typed" "cmlPtreeConversionProps" "PbaseList1_OK";
val _ = emitIn "E_OK0_typed" "cmlPtreeConversionProps" "E_OK0";
val _ = emitIn "E_OK_typed" "cmlPtreeConversionProps" "E_OK";
val _ = emitIn "AndFDecls_OK_typed" "cmlPtreeConversionProps" "AndFDecls_OK";
