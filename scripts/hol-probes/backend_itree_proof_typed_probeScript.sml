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

fun showTerm label tm = (print (label ^ "="); print_term tm; print "\n");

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

(* Local helper theorems are not exported by backend_itreeProof; replay their
   source statements or source definitions with inferred types pinned. *)
val _ = let
  val tm = ``(make_ffi (l :(ffi_outcome + word8 list) list)).oracle =
      (list_oracle : ffiname -> (ffi_outcome + word8 list) list ->
        word8 list -> word8 list ->
        (ffi_outcome + word8 list) list oracle_result) /\
    (make_ffi l).io_events = ([] :io_event list) /\
    (make_ffi l).ffi_state = l``
  in showTerm "make_ffi_simps_typed" tm end;

val _ = let
  val th = SIMP_CONV (srw_ss()) [DefnBase.one_line_ify NONE list_oracle_def]
    ``list_oracle name l ws1 ws2``
  in showTerm "list_oracle_apply_typed" (concl th) end;

val _ = let
  val rules = DB.fetch "backend_itreeProof" "trace_rel_rules";
  val parts = CONJUNCTS rules;
  val th = LIST_CONJ (List.take (parts, List.length parts - 1))
  in showTerm "trace_rel_simps_typed" (concl th) end;

val _ = let
  val tm = ``trace_rel (exact :bool) (a :α list # result option)
      (b :α list # target_itreeSem$result option) ==>
    FST b ≼ FST a``
  in showTerm "trace_rel_prefix_typed" tm end;

val _ = emit "trace_rel_CONS_typed" "trace_rel_CONS";

val _ = let
  val tm = ``ffi_invariant (f :α # β # γ list -> ffi_outcome -> δ)
      (ireturn (x :δ) :(ffi_outcome + ε list, α # β # γ list, δ) itree) =
      (!(e :α # β # γ list) (input :ffi_outcome). x ≠ f e input) /\
    ffi_invariant f (Div :(ffi_outcome + ε list, α # β # γ list, δ) itree) = T /\
    ffi_invariant f (Vis (e :α # β # γ list)
      (g :ffi_outcome + ε list ->
        (ffi_outcome + ε list, α # β # γ list, δ) itree)) = (
        (!(outcome :ffi_outcome). g (INL outcome :ffi_outcome + ε list) =
          (ireturn (f e outcome) :
            (ffi_outcome + ε list, α # β # γ list, δ) itree)) /\
        (!(input :ε list). LENGTH input ≠ LENGTH (SND (SND e)) ==>
          g (INR input :ffi_outcome + ε list) =
            (ireturn (f e FFI_failed) :
              (ffi_outcome + ε list, α # β # γ list, δ) itree)) /\
        !(input :ε list). LENGTH input = LENGTH (SND (SND e)) ==>
          ffi_invariant f (g (INR input :ffi_outcome + ε list)))``
  in showTerm "ffi_invariant_simps_typed" tm end;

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
