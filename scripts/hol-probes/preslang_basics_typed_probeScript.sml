(* Typed source declarations for the presLang basics and display helpers.
   Free variables of a theorem conclusion are printed as a ∀* prefix; HOL
   stores them as implicitly universally quantified, so their order is not
   significant. *)
val _ = loadPath :=
  (Globals.HOLDIR ^ "/src/finite_maps") ::
  !loadPath;
load "presLangTheory";
load "jsonLangTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th =
  let val fvs = free_vars (concl th) in
    (print (label ^ "=");
     if null fvs then ()
     else (print "∀*";
           app (fn v =>
             let val ts = type_to_string (type_of v)
                 val ts = if String.sub (ts, 0) = #":"
                          then String.extract (ts, 1, NONE) else ts
             in print "("; print (#1 (dest_var v));
                print " :"; print ts; print ") " end) fvs;
           print ". ");
     app (fn h => (print_term h; print " ==> ")) (hyp th);
     print_term (concl th); print "\n")
  end;

val thy = "presLang";

fun emitIn label sourceTheory name =
  case DB.lookup {Thy = sourceTheory, Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in " ^ sourceTheory ^ ">\n");

fun emit label name = emitIn label thy name;

val _ = emit "empty_item_def_typed" "empty_item_def";
val _ = emit "num_to_display_def_typed" "num_to_display_def";
val _ = emit "int_to_display_def_typed" "int_to_display_def";
val _ = emit "string_imp_def_typed" "string_imp_def";
val _ = emit "item_with_num_def_typed" "item_with_num_def";
val _ = emit "item_with_nums_def_typed" "item_with_nums_def";
val _ = emit "bool_to_display_def_typed" "bool_to_display_def";
val _ = emit "num_to_hex_def_typed" "num_to_hex_def";
val _ = emitIn "num_to_hex_digit_def_typed" "jsonLang" "num_to_hex_digit_def";
val _ = emit "num_to_hex_digit_eq_typed" "num_to_hex_digit_eq";
val _ = emit "separate_lines_def_typed" "separate_lines_def";
val _ = emit "num_to_hex_mlstring_def_typed" "num_to_hex_mlstring_def";
val _ = emit "word_to_display_def_typed" "word_to_display_def";
val _ = emit "item_with_word_def_typed" "item_with_word_def";
val _ = emit "map_to_append_def_typed" "map_to_append_def";
val _ = emit "ast_t_to_display_def_typed" "ast_t_to_display_def";
val _ = emit "source_to_strs_def_typed" "source_to_strs_def";
val _ = emit "flat_to_strs_def_typed" "flat_to_strs_def";
val _ = emit "add_name_hint_def_typed" "add_name_hint_def";
val _ = emit "commas_def_typed" "commas_def";
val _ = emit "num_set_to_display_def_typed" "num_set_to_display_def";
val _ = emit "num_to_varn_def_typed" "num_to_varn_def";
val _ = emit "num_to_varn_aux_def_typed" "num_to_varn_aux_def";
val _ = emit "num_to_varn_list_def_typed" "num_to_varn_list_def";
val _ = emit "display_num_as_varn_def_typed" "display_num_as_varn_def";
val _ = emit "data_seqs_def_typed" "data_seqs_def";
val _ = emit "attach_name_def_typed" "attach_name_def";
val _ = emit "word_size_to_display_def_typed" "word_size_to_display_def";
val _ = emit "fp_top_to_display_def_typed" "fp_top_to_display_def";
val _ = emit "thunk_mode_to_display_def_typed" "thunk_mode_to_display_def";
val _ = emit "test_to_display_def_typed" "test_to_display_def";
val _ = emit "id_to_display_def_typed" "id_to_display_def";
val _ = emit "opt_con_to_display_def_typed" "opt_con_to_display_def";
val _ = emit "asm_reg_imm_to_display_def_typed" "asm_reg_imm_to_display_def";
val _ = emit "ws_to_display_def_typed" "ws_to_display_def";
val _ = emit "asm_binop_to_display_def_typed" "asm_binop_to_display_def";
val _ = emit "asm_cmp_to_display_def_typed" "asm_cmp_to_display_def";
val _ = emit "asm_memop_to_display_def_typed" "asm_memop_to_display_def";
val _ = emit "asm_fp_to_display_def_typed" "asm_fp_to_display_def";
val _ = emit "opw_to_display_def_typed" "opw_to_display_def";
val _ = emit "fp_cmp_to_display_def_typed" "fp_cmp_to_display_def";
val _ = emit "fp_uop_to_display_def_typed" "fp_uop_to_display_def";
val _ = emit "fp_bop_to_display_def_typed" "fp_bop_to_display_def";
val _ = emit "prim_type_to_display_def_typed" "prim_type_to_display_def";
val _ = emit "opb_to_display_def_typed" "opb_to_display_def";
val _ = emit "shift_to_display_def_typed" "shift_to_display_def";
val _ = emit "thunk_op_to_display_def_typed" "thunk_op_to_display_def";
val _ = emit "lop_to_display_def_typed" "lop_to_display_def";
val _ = emit "num_to_hex_eq_typed" "num_to_hex_eq";
val _ = emit "lit_to_display_def_typed" "lit_to_display_def";
val _ = emit "arith_to_display_def_typed" "arith_to_display_def";
val _ = emit "op_to_display_def_typed" "op_to_display_def";
val _ = emit "pat_to_display_def_typed" "pat_to_display_def";
val _ = emit "exp_to_display_def_typed" "exp_to_display_def";
val _ = emit "flat_pat_to_display_def_typed" "flat_pat_to_display_def";
val _ = emit "flat_op_to_display_def_typed" "flat_op_to_display_def";
val _ = emit "flat_to_display_def_typed" "flat_to_display_def";
val _ = emit "const_part_to_display_def_typed" "const_part_to_display_def";
val _ = emit "const_to_display_def_typed" "const_to_display_def";
val _ = emit "clos_op_to_display_def_typed" "clos_op_to_display_def";
val _ = emit "clos_to_display_def_typed" "clos_to_display_def";
val _ = emit "clos_fun_to_display_def_typed" "clos_fun_to_display_def";
val _ = emit "clos_dec_to_display_def_typed" "clos_dec_to_display_def";
val _ = emit "bvl_to_display_def_typed" "bvl_to_display_def";
val _ = emit "bvl_fun_to_display_def_typed" "bvl_fun_to_display_def";
val _ = emit "bvi_to_display_def_typed" "bvi_to_display_def";
val _ = emit "bvi_fun_to_display_def_typed" "bvi_fun_to_display_def";
val _ = emit "source_to_display_dec_def_typed" "source_to_display_dec_def";

val _ = emit "stack_seqs_def_typed" "stack_seqs_def";
val _ = emit "word_seqs_def_typed" "word_seqs_def";
val _ = emit "data_prog_to_display_def_typed" "data_prog_to_display_def";
val _ = emit "data_fun_to_display_def_typed" "data_fun_to_display_def";
val _ = emit "asm_arith_to_display_def_typed" "asm_arith_to_display_def";
val _ = emit "asm_addr_to_display_def_typed" "asm_addr_to_display_def";
val _ = emit "asm_inst_to_display_def_typed" "asm_inst_to_display_def";
val _ = emit "asm_asm_to_display_def_typed" "asm_asm_to_display_def";
val _ = emit "store_name_to_display_def_typed" "store_name_to_display_def";
val _ = emit "stack_prog_to_display_def_typed" "stack_prog_to_display_def";
val _ = emit "stack_fun_to_display_def_typed" "stack_fun_to_display_def";
val _ = emit "lab_asm_to_display_def_typed" "lab_asm_to_display_def";
val _ = emit "lab_line_to_display_def_typed" "lab_line_to_display_def";
val _ = emit "lab_fun_to_display_def_typed" "lab_fun_to_display_def";
val _ = emit "word_exp_to_display_def_typed" "word_exp_to_display_def";
val _ = emit "num_sets_to_display_def_typed" "num_sets_to_display_def";
val _ = emit "word_prog_to_display_def_typed" "word_prog_to_display_def";
val _ = emit "word_fun_to_display_def_typed" "word_fun_to_display_def";
val _ = emit "clos_to_strs_def_typed" "clos_to_strs_def";
val _ = emit "bvl_to_strs_def_typed" "bvl_to_strs_def";
val _ = emit "bvi_to_strs_def_typed" "bvi_to_strs_def";
val _ = emit "data_to_strs_def_typed" "data_to_strs_def";
val _ = emit "word_to_strs_def_typed" "word_to_strs_def";
val _ = emit "stack_to_strs_def_typed" "stack_to_strs_def";
val _ = emit "lab_to_strs_def_typed" "lab_to_strs_def";

val _ = emitIn "MEM_sExp_size_typed" "displayLang" "MEM_sExp_size";

val _ = emitIn "sExp_size_def_typed" "displayLang" "sExp_size_def";

val _ = OS.Process.exit OS.Process.success;
