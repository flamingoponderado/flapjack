(* Typed source declarations for target_itreeProps. *)
load "preamble";
load "target_itreePropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble target_itreePropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="target_itreeProps",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by target_itreeProps")
  | SOME (th,_) => show label th;

val _ = emit "machine_sem_itree_typed" "machine_sem_itree";
val _ = emit "trace_prefix_machine_sem_itree_typed"
  "trace_prefix_machine_sem_itree";
val _ = emit "machine_sem_itree_eq_typed" "machine_sem_itree_eq";
val _ = emit "eval_to_def_typed" "eval_to'_def";
val _ = emit "eval_to_0_typed" "eval_to'_0";
val _ = emit "eval_to_eval_to_typed" "eval_to_eval_to'";
val _ = emit "eval_to_step_typed" "eval_to'_step";
val _ = emit "eval_to_step_alt_typed" "eval_to'_step_alt";
val _ = emit "eval_to_add_typed" "eval_to'_add";
val _ = emit "eval_to_add_alt_typed" "eval_to'_add_alt";
val _ = emit "eval_to_add_clock_typed" "eval_to'_add_clock";
val _ = emit "eval_to_agree_typed" "eval_to'_agree";
val _ = emit "eval_to_remove_clock_typed" "eval_to'_remove_clock";
val _ = emit "eval_to_min_typed" "eval_to'_min";
val _ = emit "eval_to_Ret_FinalFFI_typed" "eval_to'_Ret_FinalFFI";
val _ = emit "Sh_not_Ext_typed" "Sh_not_Ext";
val _ = emit "not_Sh_Ext_typed" "not_Sh_Ext";
val _ = emit "eval_to_1_Vis_typed" "eval_to'_1_Vis";
val _ = emit "eval_typed" "eval";
val _ = emit "eval_alt_def_typed" "eval_alt_def";
val _ = emit "eval_prefix_typed" "eval_prefix";
