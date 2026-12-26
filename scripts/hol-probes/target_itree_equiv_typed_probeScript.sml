(* Typed source declarations for target_itreeEquiv. *)
load "preamble";
load "target_itreeEquivTheory";
open HolKernel Parse boolLib bossLib;
open preamble target_itreeEquivTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="target_itreeEquiv",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by target_itreeEquiv")
  | SOME (th,_) => show label th;

val _ = emit "evaluate_prime_def_typed" "evaluate'_def";
val _ = emit "evaluate_prime_0_typed" "evaluate'_0";
val _ = emit "evaluate_evaluate_prime_typed" "evaluate_evaluate'";
val _ = emit "evaluate_prime_step_typed" "evaluate'_step";
val _ = emit "evaluate_prime_step_alt_typed" "evaluate'_step_alt";
val _ = emit "evaluate_prime_add_typed" "evaluate'_add";
val _ = emit "evaluate_prime_add_alt_typed" "evaluate'_add_alt";
val _ = emit "evaluate_prime_io_events_mono_typed" "evaluate'_io_events_mono";
val _ = emit "evaluate_prime_add_clock_typed" "evaluate'_add_clock";
val _ = emit "evaluate_prime_agree_typed" "evaluate'_agree";
val _ = emit "evaluate_prime_remove_clock_typed" "evaluate'_remove_clock";
val _ = emit "evaluate_prime_min_typed" "evaluate'_min";
val _ = emit "evaluate_prime_1_ffi_unchanged_typed" "evaluate'_1_ffi_unchanged";
val _ = emit "evaluate_prime_1_ffi_changed_typed" "evaluate'_1_ffi_changed";
val _ = emit "evaluate_prime_1_ffi_failed_typed" "evaluate'_1_ffi_failed";
val _ = emit "halt_rel_def_typed" "halt_rel_def";
val _ = emit "eval_to_evaluate_halt_rel_typed" "eval_to'_evaluate'_halt_rel";
val _ = emit "eval_to_evaluate_error_typed" "eval_to'_evaluate'_error";
val _ = emit "eval_to_evaluate_timeout_typed" "eval_to'_evaluate'_timeout";
val _ = emit "eval_evaluate_halt_rel_typed" "eval_evaluate_halt_rel";
val _ = emit "eval_evaluate_error_typed" "eval_evaluate_error";
val _ = emit "eval_evaluate_timeout_typed" "eval_evaluate_timeout";
val _ = emit "evaluate_1_ffi_changed_eval_to_typed" "evaluate'_1_ffi_changed_eval_to'";
val _ = emit "evaluate_1_ffi_failed_eval_to_typed" "evaluate'_1_ffi_failed_eval_to'";
val _ = emit "eval_to_1_ffi_evaluate_typed" "eval_to'_1_ffi_evaluate";
val _ = emit "trace_prefix_machine_error_typed" "trace_prefix_machine_error";
val _ = emit "trace_prefix_machine_halt_typed" "trace_prefix_machine_halt";
val _ = emit "trace_prefix_machine_ffi_error_typed" "trace_prefix_machine_ffi_error";
val _ = emit "trace_prefix_evaluate_io_events_typed" "trace_prefix_evaluate'_io_events";
val _ = emit "evaluate_trace_prefix_io_events_typed" "evaluate'_trace_prefix_io_events";
val _ = emit "evaluate_trace_prefix_diverge_typed" "evaluate'_trace_prefix_diverge";
val _ = emit "lprefix_chain_evaluate_typed" "lprefix_chain_evaluate'";
val _ = emit "itree_machine_semantics_typed" "itree_machine_semantics";

fun showTerm label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = showTerm "halt_rel_alt_def_typed"
  ``!(h :target_itreeSem$result).
      halt_rel h Success = (h = Termination) /\
      halt_rel h Resource_limit_hit = (h = OutOfMemory) /\
      halt_rel h (FFI_outcome _) = F``;

val _ = showTerm "halt_rel_imps_typed"
  ``halt_rel (r :target_itreeSem$result) (h :outcome) ==>
      (r <> Error /\ !(p :ffiname # word8 list # word8 list)
        (out :ffi_outcome). r <> FinalFFI p out)``;

val _ = showTerm "mk_ffi_I_typed"
  ``!(ffi :'ffi ffi_state).
      (ffi with <| oracle := ffi.oracle; ffi_state := ffi.ffi_state |>) = ffi``;

val _ = show "trace_prefix_machine_halt_alt_typed"
  (Q.INST [`oracle` |-> `ffi.oracle`, `ffi_st` |-> `ffi.ffi_state`]
    target_itreeEquivTheory.trace_prefix_machine_halt |> SRULE []);

val _ = show "trace_prefix_machine_error_alt_typed"
  (Q.INST [`oracle` |-> `ffi.oracle`, `ffi_st` |-> `ffi.ffi_state`]
    target_itreeEquivTheory.trace_prefix_machine_error |> SRULE []);

val _ = show "trace_prefix_machine_ffi_error_alt_typed"
  (Q.INST [`oracle` |-> `ffi.oracle`, `ffi_st` |-> `ffi.ffi_state`]
    target_itreeEquivTheory.trace_prefix_machine_ffi_error |> SRULE []);
