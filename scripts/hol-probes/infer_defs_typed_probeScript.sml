(* Typed captures for the inference definition equations and their HOL
   expanded forms. Loads the built inferTheory from the pinned CakeML tree. *)
load "inferTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val _ = show "add_constraint_def_typed" inferTheory.add_constraint_def;
val _ = show "add_constraints_def_typed" inferTheory.add_constraints_def;
val _ = show "constrain_op_def_typed" inferTheory.constrain_op_def;
val _ = show "constrain_op_case_def_typed" inferTheory.constrain_op_case_def;
val _ = show "constrain_op_expand_typed" inferTheory.constrain_op_expand;
val _ = show "constrain_op_error_msg_sanity_typed" inferTheory.constrain_op_error_msg_sanity;
val _ = show "infer_p_def_typed" inferTheory.infer_p_def;
val _ = show "infer_p_expand_typed" inferTheory.infer_p_expand;
val _ = show "infer_e_def_typed" inferTheory.infer_e_def;
val _ = show "infer_e_expand_typed" inferTheory.infer_e_expand;
val _ = show "infer_d_def_typed" inferTheory.infer_d_def;
val _ = show "infer_d_expand_typed" inferTheory.infer_d_expand;
val _ = show "infertype_prog_def_typed" inferTheory.infertype_prog_def;
val _ = show "infertype_prog_inc_def_typed" inferTheory.infertype_prog_inc_def;
val _ = show "pure_add_constraints_def_typed" inferTheory.pure_add_constraints_def;
val _ = show "sub_completion_def_typed" inferTheory.sub_completion_def;
