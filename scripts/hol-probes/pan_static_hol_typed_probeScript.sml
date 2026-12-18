(* Typed captures for the panStatic HOL-shaped carriers and map-free helpers
   (task 273). The datatypes come from TypeBase; the definitions are exported
   theorems of panStaticTheory. See scripts/hol-probes/README.md for the build
   recipe and the CAKEML load path. *)
load "preamble";
load "panStaticTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open panStaticTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

fun emit_exported label name =
  case DB.lookup {Thy="panStatic",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = dt_label "staterr_typed" "staterr";
val _ = dt_label "based_typed" "based";
val _ = dt_label "shaped_based_typed" "shaped_based";
val _ = dt_label "reachable_typed" "reachable";
val _ = dt_label "last_stmt_typed" "last_stmt";
val _ = dt_label "func_info_typed" "func_info";
val _ = dt_label "local_info_typed" "local_info";
val _ = dt_label "global_info_typed" "global_info";
val _ = dt_label "scope_typed" "scope";
val _ = dt_label "exp_return_typed" "exp_return";
val _ = dt_label "exps_return_typed" "exps_return";
val _ = dt_label "scoped_id_typed" "scoped_id";
val _ = dt_label "context_typed" "context";
val _ = dt_label "prog_return_typed" "prog_return";

val _ = emit_exported "sh_bd_from_sh_def_typed" "sh_bd_from_sh_def";
val _ = emit_exported "sh_bd_from_bd_def_typed" "sh_bd_from_bd_def";
val _ = emit_exported "sh_bd_has_shape_def_typed" "sh_bd_has_shape_def";
val _ = emit_exported "sh_bd_eq_shapes_def_typed" "sh_bd_eq_shapes_def";
val _ = emit_exported "index_sh_bd_def_typed" "index_sh_bd_def";
val _ = emit_exported "field_sh_bd_def_typed" "field_sh_bd_def";
val _ = emit_exported "based_merge_def_typed" "based_merge_def";
val _ = emit_exported "sh_bd_branch_def_typed" "sh_bd_branch_def";
val _ = emit_exported "sh_bd_to_str_def_typed" "sh_bd_to_str_def";
val _ = emit_exported "last_to_str_def_typed" "last_to_str_def";
val _ = emit_exported "next_is_reachable_def_typed" "next_is_reachable_def";
val _ = emit_exported "next_now_unreachable_def_typed" "next_now_unreachable_def";
val _ = emit_exported "reached_warnable_def_typed" "reached_warnable_def";
val _ = emit_exported "branch_last_stmt_def_typed" "branch_last_stmt_def";
val _ = emit_exported "seq_last_stmt_def_typed" "seq_last_stmt_def";
val _ = emit_exported "get_scope_desc_def_typed" "get_scope_desc_def";
val _ = emit_exported "get_scope_msg_def_typed" "get_scope_msg_def";
val _ = emit_exported "primitive_idents_def_typed" "primitive_idents_def";
val _ = emit_exported "add_primitive_hint_def_typed" "add_primitive_hint_def";
val _ = emit_exported "get_redec_msg_def_typed" "get_redec_msg_def";
val _ = emit_exported "get_memop_msg_def_typed" "get_memop_msg_def";
val _ = emit_exported "get_oparg_msg_def_typed" "get_oparg_msg_def";
val _ = emit_exported "get_unreach_msg_def_typed" "get_unreach_msg_def";
val _ = emit_exported "get_rogue_msg_def_typed" "get_rogue_msg_def";
val _ = emit_exported "get_non_word_msg_def_typed" "get_non_word_msg_def";
val _ = emit_exported "get_shape_mismatch_msg_def_typed" "get_shape_mismatch_msg_def";
val _ = emit_exported "get_implementation_err_msg_def_typed" "get_implementation_err_msg_def";
val _ = emit_exported "first_repeat_def_typed" "first_repeat_def";
val _ = emit_exported "binop_to_str_def_typed" "binop_to_str_def";
val _ = emit_exported "panop_to_str_def_typed" "panop_to_str_def";
val _ = emit_exported "primop_to_str_def_typed" "primop_to_str_def";
val _ = emit_exported "check_fun_name_def_typed" "check_fun_name_def";
val _ = emit_exported "check_global_var_def_typed" "check_global_var_def";
val _ = emit_exported "check_local_var_def_typed" "check_local_var_def";
val _ = emit_exported "check_redec_var_def_typed" "check_redec_var_def";
val _ = emit_exported "check_operands_def_typed" "check_operands_def";
val _ = emit_exported "check_primitive_args_def_typed" "check_primitive_args_def";
val _ = emit_exported "check_func_args_def_typed" "check_func_args_def";
val _ = emit_exported "check_struct_fields_def_typed" "check_struct_fields_def";
val _ = emit_exported "check_export_params_def_typed" "check_export_params_def";
val _ = emit_exported "check_shape_def_typed" "check_shape_def";
val _ = emit_exported "check_id_shapes_def_typed" "check_id_shapes_def";
val _ = emit_exported "static_check_exp_def_typed" "static_check_exp_def";
val _ = emit_exported "static_check_prog_def_typed" "static_check_prog_def";
val _ = emit_exported "static_check_progs_def_typed" "static_check_progs_def";
val _ = emit_exported "static_check_decls_def_typed" "static_check_decls_def";
val _ = emit_exported "branch_loc_inf_def_typed" "branch_loc_inf_def";
val _ = emit_exported "seq_loc_inf_def_typed" "seq_loc_inf_def";
val _ = emit_exported "static_check_names_def_typed" "static_check_names_def";
val _ = emit_exported "static_check_def_typed" "static_check_def";
