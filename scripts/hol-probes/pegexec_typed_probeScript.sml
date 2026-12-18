(* Typed captures for the generic PEG machine of `pegexecScript.sml`
   (`pegexecTheory` is built in the HOL installation).  Datatypes are captured
   through their case equations so the constructor argument types are visible. *)
load "pegexecTheory";
open HolKernel Parse boolLib bossLib;
open pegexecTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun showType label ty = (print (label ^ "=");
  Lib.with_flag (Globals.show_types, true)
    print_term (concl (TypeBase.case_def_of ty));
  print "\n");

val _ = showType "kont_typed" ``:('a,'b,'c,'e) kont``;
val _ = showType "evalcase_typed" ``:('a,'b,'c,'e) evalcase``;
val _ = emit "poplist_aux_def_typed" pegexecTheory.poplist_aux_def;
val _ = emit "poplistval_def_typed" pegexecTheory.poplistval_def;
val _ = emit "coreloop_def_typed" pegexecTheory.coreloop_def;
val _ = emit "peg_exec_def_typed" pegexecTheory.peg_exec_def;
val _ = emit "applykont_def_typed" pegexecTheory.applykont_def;
val _ = emit "coreloop_result_typed" pegexecTheory.coreloop_result;
val _ = emit "coreloop_Looped_typed" pegexecTheory.coreloop_Looped;
val _ = emit "MAXerr_id_typed" pegexecTheory.MAXerr_id;
val _ = emit "peg_exec_thm_typed" pegexecTheory.peg_exec_thm;
val _ = emit "applykont_thm_typed" pegexecTheory.applykont_thm;
val _ = emit "peg_nt_thm_typed" pegexecTheory.peg_nt_thm;
val _ = emit "exec_correct_typed" pegexecTheory.exec_correct;
val _ = emit "pegexec_succeeds_typed" pegexecTheory.pegexec_succeeds;
val _ = emit "pegexec_fails_typed" pegexecTheory.pegexec_fails;
val _ = emit "pegexec_typed" pegexecTheory.pegexec;
val _ = emit "peg_eval_executed_typed" pegexecTheory.peg_eval_executed;
val _ = emit "destResult_def_typed" pegexecTheory.destResult_def;
val _ = emit "pegparse_def_typed" pegexecTheory.pegparse_def;
val _ = emit "pegparse_eq_SOME_typed" pegexecTheory.pegparse_eq_SOME;
val _ = emit "pegparse_eq_NONE_typed" pegexecTheory.pegparse_eq_NONE;
val _ = emit "peg_exec_total_typed" pegexecTheory.peg_exec_total;
val _ = emit "coreloop_total_typed" pegexecTheory.coreloop_total;
