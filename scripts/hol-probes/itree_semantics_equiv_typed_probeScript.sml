(* Typed captures for the itree_semanticsEquivScript declarations and the
   smallStepProps prerequisites they use.  The theories are built in the
   private pinned CakeML probe copy; see scripts/hol-probes/README.md. *)
load "preamble";
load "smallStepPropsTheory";
load "itree_semanticsEquivTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

(* smallStepProps prerequisites needed by itree_semanticsEquiv *)
val _ = (print "small_eval_decs_type_typed=");
  print (type_to_string (type_of ``smallStepProps$small_eval_decs``));
  print "\n";
val _ = emit "small_eval_decs_rules_typed"
  smallStepPropsTheory.small_eval_decs_rules;
val _ = emit "small_eval_decs_cases_typed"
  smallStepPropsTheory.small_eval_decs_cases;
val _ = emit "decl_step_to_Ddone_typed"
  smallStepPropsTheory.decl_step_to_Ddone;
val _ = emit "e_step_ffi_changed_typed"
  smallStepPropsTheory.e_step_ffi_changed;
val _ = emit "decl_step_ffi_changed_typed"
  smallStepPropsTheory.decl_step_ffi_changed;

val _ = emit "dstate_of_def_typed" itree_semanticsEquivTheory.dstate_of_def;
val _ = emit "itree_of_def_typed" itree_semanticsEquivTheory.itree_of_def;
val _ = emit "do_app_cases_typed"
  itree_semanticsEquivTheory.do_app_cases;
val _ = emit "do_app_rel_typed"
  itree_semanticsEquivTheory.do_app_rel;
val _ = emit "application_rel_typed"
  itree_semanticsEquivTheory.application_rel;
val _ = emit "application_rel_FFI_type_error_typed"
  itree_semanticsEquivTheory.application_rel_FFI_type_error;
val _ = emit "application_rel_FFI_step_typed"
  itree_semanticsEquivTheory.application_rel_FFI_step;
val _ = emit "dstep_ExpVal_Exp_typed"
  itree_semanticsEquivTheory.dstep_ExpVal_Exp;
val _ = emit "decl_step_ExpVal_Exp_typed"
  itree_semanticsEquivTheory.decl_step_ExpVal_Exp;
val _ = emit "step_result_rel_single_typed"
  itree_semanticsEquivTheory.step_result_rel_single;
val _ = emit "is_Dffi_eq_is_Effi_single_typed"
  itree_semanticsEquivTheory.is_Dffi_eq_is_Effi_single;
val _ = emit "dstep_result_rel_single_typed"
  itree_semanticsEquivTheory.dstep_result_rel_single;
val _ = emit "dstep_result_rel_n_typed"
  itree_semanticsEquivTheory.dstep_result_rel_n;
val _ = emit "estep_to_Effi_typed"
  itree_semanticsEquivTheory.estep_to_Effi;
val _ = emit "dstep_to_Dffi_typed"
  itree_semanticsEquivTheory.dstep_to_Dffi;
val _ = emit "decl_step_ffi_changed_dstep_to_Dffi_typed"
  itree_semanticsEquivTheory.decl_step_ffi_changed_dstep_to_Dffi;
val _ = emit "dstep_result_rel_single_FFI_typed"
  itree_semanticsEquivTheory.dstep_result_rel_single_FFI;
val _ = emit "step_result_rel_single_FFI_error_typed"
  itree_semanticsEquivTheory.step_result_rel_single_FFI_error;
val _ = emit "dstep_result_rel_single_FFI_strong_typed"
  itree_semanticsEquivTheory.dstep_result_rel_single_FFI_strong;
val _ = emit "dstep_result_rel_single_FFI_error_typed"
  itree_semanticsEquivTheory.dstep_result_rel_single_FFI_error;
val _ = emit "dstep_result_rel_single'_typed"
  itree_semanticsEquivTheory.dstep_result_rel_single';
val _ = emit "dstep_result_rel_n'_typed"
  itree_semanticsEquivTheory.dstep_result_rel_n';
val _ = emit "interp_Ret_Termination_typed"
  itree_semanticsEquivTheory.interp_Ret_Termination;
val _ = emit "interp_Ret_Error_typed"
  itree_semanticsEquivTheory.interp_Ret_Error;
val _ = emit "interp_Div_typed"
  itree_semanticsEquivTheory.interp_Div;
val _ = emit "dstep_not_SharedMem_typed"
  itree_semanticsEquivTheory.dstep_not_SharedMem;
val _ = emit "do_app_not_SharedMem_typed"
  itree_semanticsEquivTheory.do_app_not_SharedMem;
val _ = emit "application_not_SharedMem_typed"
  itree_semanticsEquivTheory.application_not_SharedMem;
val _ = emit "decl_step_not_SharedMem_typed"
  itree_semanticsEquivTheory.decl_step_not_SharedMem;
val _ = emit "trace_prefix_dec_Error_typed"
  itree_semanticsEquivTheory.trace_prefix_dec_Error;
val _ = emit "trace_prefix_dec_Termination_typed"
  itree_semanticsEquivTheory.trace_prefix_dec_Termination;
val _ = emit "trace_prefix_dec_FinalFFI_typed"
  itree_semanticsEquivTheory.trace_prefix_dec_FinalFFI;
val _ = emit "decl_step_trace_prefix_io_events_lemma_typed"
  itree_semanticsEquivTheory.decl_step_trace_prefix_io_events_lemma;
val _ = emit "trace_prefix_decl_step_io_events_lemma_typed"
  itree_semanticsEquivTheory.trace_prefix_decl_step_io_events_lemma;
val _ = emit "dstate_rel_dstate_of_typed"
  itree_semanticsEquivTheory.dstate_rel_dstate_of;
val _ = emit "small_eval_decs_eq_Dlocal_typed"
  itree_semanticsEquivTheory.small_eval_decs_eq_Dlocal;
val _ = emit "small_eval_decs_trace_prefix_termination_typed"
  itree_semanticsEquivTheory.small_eval_decs_trace_prefix_termination;
val _ = emit "trace_prefix_small_eval_decs_termination_typed"
  itree_semanticsEquivTheory.trace_prefix_small_eval_decs_termination;
val _ = emit "small_eval_decs_trace_prefix_type_error_typed"
  itree_semanticsEquivTheory.small_eval_decs_trace_prefix_type_error;
val _ = emit "trace_prefix_small_eval_decs_type_error_typed"
  itree_semanticsEquivTheory.trace_prefix_small_eval_decs_type_error;
val _ = emit "small_eval_decs_trace_prefix_ffi_error_typed"
  itree_semanticsEquivTheory.small_eval_decs_trace_prefix_ffi_error;
val _ = emit "trace_prefix_small_eval_decs_ffi_error_typed"
  itree_semanticsEquivTheory.trace_prefix_small_eval_decs_ffi_error;
val _ = emit "decl_step_trace_prefix_io_events_typed"
  itree_semanticsEquivTheory.decl_step_trace_prefix_io_events;
val _ = emit "trace_prefix_decl_step_io_events_typed"
  itree_semanticsEquivTheory.trace_prefix_decl_step_io_events;
val _ = emit "start_dstate_typed"
  itree_semanticsEquivTheory.start_dstate;
val _ = emit "start_env_typed"
  itree_semanticsEquivTheory.start_env;
val _ = emit "prim_sem_env_change_ffi_typed"
  itree_semanticsEquivTheory.prim_sem_env_change_ffi;
val _ = emit "itree_semantics_itree_of_typed"
  itree_semanticsEquivTheory.itree_semantics_itree_of;

fun showTerm label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = showTerm "FST_THM_typed" ``FST = λ(x,y,z). x``;
