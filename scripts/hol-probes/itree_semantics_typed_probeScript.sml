(* Typed captures for the smallStep declarations that itree_semantics reuses
   (exp_val_exn, the declaration context, its helper functions) and for the
   itree_semanticsScript declarations themselves.  The theories are built in
   the private pinned CakeML probe copy; see scripts/hol-probes/README.md. *)
load "preamble";
load "smallStepTheory";
load "itree_semanticsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitDatatype label ty =
  let
    val cs = TypeBase.constructors_of ty
    val parts = List.map (fn c =>
      let val (n, t) = dest_const c
      in n ^ ":" ^ type_to_string t end) cs
  in
    print (label ^ "=");
    print (String.concatWith "; " parts);
    print "\n"
  end;

val _ = emitDatatype "exp_val_exn_typed" ``:smallStep$exp_val_exn``;
val _ = emitDatatype "decl_ctxt_frame_typed" ``:smallStep$decl_ctxt_frame``;
val _ = (print "decl_ctxt_typed=Type decl_ctxt = ");
  print (type_to_string (Parse.Type [QUOTE ":smallStep$decl_ctxt_frame list"]));
  print "\n";
val _ = emit "empty_dec_env_def_typed" smallStepTheory.empty_dec_env_def;
val _ = emit "lift_dec_env_def_typed" smallStepTheory.lift_dec_env_def;
val _ = emit "collapse_env_def_typed" smallStepTheory.collapse_env_def;

val _ = emitDatatype "app_result_typed" ``:itree_semantics$app_result``;
val _ = emitDatatype "ctxt_frame_typed" ``:itree_semantics$ctxt_frame``;
val _ = (print "ctxt_typed=Type ctxt = ");
  print (type_to_string (Parse.Type [QUOTE
    ":itree_semantics$ctxt_frame # semanticPrimitives$v semanticPrimitives$sem_env"]));
  print "\n";
val _ = (print "small_state_typed=Type small_state = ");
  print (type_to_string (Parse.Type [QUOTE
    ":semanticPrimitives$v semanticPrimitives$sem_env # semanticPrimitives$v semanticPrimitives$store # smallStep$exp_val_exn # (itree_semantics$ctxt_frame # semanticPrimitives$v semanticPrimitives$sem_env) list"]));
  print "\n";
val _ = emitDatatype "estep_result_typed" ``:itree_semantics$estep_result``;
val _ = emitDatatype "dstate_typed" ``:itree_semantics$dstate``;
val _ = emitDatatype "deval_typed" ``:itree_semantics$deval``;
val _ = emitDatatype "dstep_result_typed" ``:itree_semantics$dstep_result``;
val _ = emitDatatype "next_res_typed" ``:itree_semantics$next_res``;
val _ = emitDatatype "result_typed" ``:itree_semantics$result``;

val _ = emit "thunk_op_def_typed" itree_semanticsTheory.thunk_op_def;
val _ = emit "do_app_def_typed" itree_semanticsTheory.do_app_def;
val _ = emit "push_def_typed" itree_semanticsTheory.push_def;
val _ = emit "return_def_typed" itree_semanticsTheory.return_def;
val _ = emit "application_def_typed" itree_semanticsTheory.application_def;
val _ = emit "continue_def_typed" itree_semanticsTheory.continue_def;
val _ = emit "exn_continue_def_typed" itree_semanticsTheory.exn_continue_def;
val _ = emit "estep_def_typed" itree_semanticsTheory.estep_def;
val _ = emit "dreturn_def_typed" itree_semanticsTheory.dreturn_def;
val _ = emit "dpush_def_typed" itree_semanticsTheory.dpush_def;
val _ = emit "dcontinue_def_typed" itree_semanticsTheory.dcontinue_def;
val _ = emit "dstep_def_typed" itree_semanticsTheory.dstep_def;
val _ = emit "is_halt_def_typed" itree_semanticsTheory.is_halt_def;
val _ = emit "step_n_def_typed" itree_semanticsTheory.step_n_def;
val _ = emit "step_until_halt_def_typed" itree_semanticsTheory.step_until_halt_def;
val _ = emit "cml_itree_unfold_err_def_typed"
  itree_semanticsTheory.cml_itree_unfold_err_def;
val _ = emit "interp_def_typed" itree_semanticsTheory.interp_def;
val _ = emit "start_dstate_def_typed" itree_semanticsTheory.start_dstate_def;
val _ = emit "start_env_def_typed" itree_semanticsTheory.start_env_def;
val _ = emit "itree_semantics_def_typed" itree_semanticsTheory.itree_semantics_def;
val _ = (print "safe_itree_type_typed=");
  print (type_to_string (type_of ``itree_semantics$safe_itree``)); print "\n";
val _ = emit "safe_itree_rules_typed" itree_semanticsTheory.safe_itree_rules;
val _ = emit "safe_itree_coind_typed" itree_semanticsTheory.safe_itree_coind;
val _ = emit "safe_itree_cases_typed" itree_semanticsTheory.safe_itree_cases;
