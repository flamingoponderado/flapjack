(* Typed captures for inferProps declarations needed by the inference soundness
   proof scripts. Loads the built inferPropsTheory. *)
load "inferPropsTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="inferProps",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "infer_st_rewrs_typed" "infer_st_rewrs";
val _ = emit_exported "n_fresh_uvar_success_typed" "n_fresh_uvar_success";
val _ = emit_exported "add_constraint_success_typed" "add_constraint_success";
val _ = emit_exported "success_eqns_typed" "success_eqns";
val _ = emit_exported "constrain_op_success_typed" "constrain_op_success";
val _ = emit_exported "infer_funs_length_typed" "infer_funs_length";
val _ = emit_exported "infer_p_bindings_typed" "infer_p_bindings";
val _ = emit_exported "pure_add_constraints_apply_typed" "pure_add_constraints_apply";
val _ = emit_exported "pure_add_constraints_append_typed" "pure_add_constraints_append";
val _ = emit_exported "infer_p_constraints_typed" "infer_p_constraints";
val _ = emit_exported "infer_e_constraints_typed" "infer_e_constraints";
val _ = emit_exported "pure_add_constraints_wfs_typed" "pure_add_constraints_wfs";
val _ = emit_exported "infer_p_next_uvar_mono_typed" "infer_p_next_uvar_mono";
val _ = emit_exported "infer_e_next_uvar_mono_typed" "infer_e_next_uvar_mono";
val _ = emit_exported "infer_p_wfs_typed" "infer_p_wfs";
val _ = emit_exported "infer_e_wfs_typed" "infer_e_wfs";
val _ = emit_exported "t_unify_check_s_typed" "t_unify_check_s";
val _ = emit_exported "pure_add_constraints_check_s_typed" "pure_add_constraints_check_s";
val _ = emit_exported "infer_p_check_t_typed" "infer_p_check_t";
val _ = emit_exported "infer_p_check_s_typed" "infer_p_check_s";
val _ = emit_exported "infer_e_check_t_typed" "infer_e_check_t";
val _ = emit_exported "constrain_op_check_t_typed" "constrain_op_check_t";
val _ = emit_exported "constrain_op_check_s_typed" "constrain_op_check_s";
val _ = emit_exported "infer_e_check_s_typed" "infer_e_check_s";
val _ = emit_exported "infer_p_next_id_const_typed" "infer_p_next_id_const";
val _ = emit_exported "infer_e_next_id_const_typed" "infer_e_next_id_const";
val _ = emit_exported "infer_d_check_typed" "infer_d_check";
val _ = emit_exported "infer_d_next_id_mono_typed" "infer_d_next_id_mono";
val _ = emit_exported "sub_completion_wfs_typed" "sub_completion_wfs";
val _ = emit_exported "generalise_complete_typed" "generalise_complete";
val _ = emit_exported "generalise_subst_exist_typed" "generalise_subst_exist";
