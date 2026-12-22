(* Typed source declarations for backend_itreeProof. *)
load "preamble";
load "targetPropsTheory";
load "backend_itreeProofTheory";
open HolKernel Parse boolLib bossLib;
open preamble targetPropsTheory backend_itreeProofTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetchBackend name = DB.lookup {Thy="backend_itreeProof",Name=name};
fun fetchTarget name = DB.lookup {Thy="targetProps",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetchBackend name of
    NONE => raise Fail (label ^ " is not exported by backend_itreeProof")
  | SOME (th,_) => show label th;

fun emit_exported label name =
  case fetchTarget name of
    NONE => raise Fail (label ^ " is not exported by targetProps")
  | SOME (th,_) => show label th;

val _ = emit "prune_typed" "prune_rules";
val _ = emit "prune_cases_typed" "prune_cases";
val _ = emit "prune_coind_typed" "prune_coind";
val _ = emit "same_up_to_oom_def_typed" "same_up_to_oom_def";
val _ = emit "bisimilar_up_to_oom_def_typed"
  "bisimilar_up_to_oom_def";
val _ = emit "list_oracle_def_typed" "list_oracle_def";
val _ = emit "make_ffi_def_typed" "make_ffi_def";
val _ = emit "trace_rel_typed" "trace_rel_rules";
val _ = emit "trace_rel_cases_typed" "trace_rel_cases";
val _ = emit "trace_rel_ind_typed" "trace_rel_ind";
val _ = emit "ffi_invariant_typed" "ffi_invariant_rules";
val _ = emit "ffi_invariant_coind_typed"
  "ffi_invariant_coind";
val _ = emit "ffi_respects_convention_typed"
  "ffi_respects_convention_rules";
val _ = emit "ffi_respects_convention_coind_typed"
  "ffi_respects_convention_coind";
val _ = emit "prune_eq_bisimilar_up_to_oom_typed"
  "prune_eq_bisimilar_up_to_oom";
val _ = emit "trace_rel_CONS_typed" "trace_rel_CONS";
val _ = emit "ffi_invariant_itree_of_typed"
  "ffi_invariant_itree_of";
val _ = emit "ffi_invariant_machine_sem_itree_typed"
  "ffi_invariant_machine_sem_itree";
val _ = emit "extend_no_oom_typed" "extend_no_oom";
val _ = emit "safe_itree_trace_prefix_Error_typed"
  "safe_itree_trace_prefix_Error";
val _ = emit "trace_rel_IMP_bisimilar_up_to_oom_typed"
  "trace_rel_IMP_bisimilar_up_to_oom";
val _ = emit "oracle_IMP_itree_preservation_typed"
  "oracle_IMP_itree_preservation";
val _ = emit "itree_compile_correct_typed"
  "itree_compile_correct";
val _ = emit_exported "machine_sem_total_typed" "machine_sem_total";
