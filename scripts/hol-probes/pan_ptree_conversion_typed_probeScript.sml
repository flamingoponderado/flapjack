(* Typed captures for cakeml/pancake/parser/panPtreeConversionScript.sml. *)
load "panPtreeConversionTheory";
open HolKernel Parse boolLib bossLib panPtreeConversionTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "panPtreeConversion", Name = name} of
    SOME (th, _) => show label th
  | NONE => raise Fail ("missing panPtreeConversion declaration " ^ name);

val _ = emit "ptree_destLf_def_typed" "destLf_def";
val _ = emit "ptree_destTOK_def_typed" "destTOK_def";
val _ = emit "ptree_tokcheck_def_typed" "tokcheck_def";
val _ = emit "ptree_dest_annot_tok_def_typed" "dest_annot_tok_def";
val _ = emit "ptree_kw_def_typed" "kw_def";
val _ = emit "ptree_isNT_def_typed" "isNT_def";
val _ = emit "ptree_argsNT_def_typed" "argsNT_def";
val _ = emit "ptree_is_add_with_carry_def_typed" "is_add_with_carry_def";
val _ = emit "ptree_conv_int_def_typed" "conv_int_def";
val _ = emit "ptree_conv_nat_def_typed" "conv_nat_def";
val _ = emit "ptree_conv_const_def_typed" "conv_const_def";
val _ = emit "ptree_conv_ident_def_typed" "conv_ident_def";
val _ = emit "ptree_conv_ffi_ident_def_typed" "conv_ffi_ident_def";
val _ = emit "ptree_conv_var_def_typed" "conv_var_def";
val _ = emit "ptree_binaryExps_def_typed" "binaryExps_def";
val _ = emit "ptree_panExps_def_typed" "panExps_def";
val _ = emit "ptree_isSubOp_def_typed" "isSubOp_def";
val _ = emit "ptree_conv_binop_def_typed" "conv_binop_def";
val _ = emit "ptree_conv_panop_def_typed" "conv_panop_def";
val _ = emit "ptree_conv_shift_def_typed" "conv_shift_def";
val _ = emit "ptree_conv_cmp_def_typed" "conv_cmp_def";
val _ = emit "ptree_conv_default_shape_def_typed" "conv_default_shape_def";
val _ = emit "ptree_conv_Shape_def_typed" "conv_Shape_def";
val _ = emit "ptree_conv_params_def_typed" "conv_params_def";
val _ = emit "ptree_conv_Exp_def_typed" "conv_Exp_def";
val _ = emit "ptree_conv_NonRecStmt_def_typed" "conv_NonRecStmt_def";
val _ = emit "ptree_parsetree_locs_def_typed" "parsetree_locs_def";
val _ = emit "ptree_posn_string_def_typed" "posn_string_def";
val _ = emit "ptree_locs_comment_def_typed" "locs_comment_def";
val _ = emit "ptree_add_locs_annot_def_typed" "add_locs_annot_def";
val _ = emit "ptree_conv_Dec_def_typed" "conv_Dec_def";
val _ = emit "ptree_conv_GlobalDec_def_typed" "conv_GlobalDec_def";
val _ = emit "ptree_conv_ExnDec_def_typed" "conv_ExnDec_def";
val _ = emit "ptree_conv_DecCall_def_typed" "conv_DecCall_def";
val _ = emit "ptree_conv_Ret_def_typed" "conv_Ret_def";
val _ = emit "ptree_conv_Prog_def_typed" "conv_Prog_def";
val _ = emit "ptree_conv_inline_def_typed" "conv_inline_def";
val _ = emit "ptree_conv_export_def_typed" "conv_export_def";
val _ = emit "ptree_conv_FieldNameList_def_typed" "conv_FieldNameList_def";
val _ = emit "ptree_conv_StructName_def_typed" "conv_StructName_def";
val _ = emit "ptree_conv_TopDec_def_typed" "conv_TopDec_def";
val _ = emit "ptree_conv_TopDecList_def_typed" "conv_TopDecList_def";
val _ = emit "ptree_parse_to_ast_def_typed" "parse_to_ast_def";
val _ = emit "ptree_collect_globals_def_typed" "collect_globals_def";
val _ = emit "ptree_localise_exp_def_typed" "localise_exp_def";
val _ = emit "ptree_localise_prog_def_typed" "localise_prog_def";
val _ = emit "ptree_localise_topdec_def_typed" "localise_topdec_def";
val _ = emit "ptree_localise_topdecs_def_typed" "localise_topdecs_def";
val _ = emit "ptree_parse_topdecs_to_ast_def_typed" "parse_topdecs_to_ast_def";
