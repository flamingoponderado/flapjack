(* Typed captures for the smallStep semantics declarations and the
   itree_semanticsProps definitions/results needed next.  The theories are
   built in the private pinned CakeML probe copy; see
   scripts/hol-probes/README.md. *)
load "preamble";
load "smallStepTheory";
load "smallStepPropsTheory";
load "itree_semanticsTheory";
load "itree_semanticsPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]); print "\n");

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

val _ = emitDatatype "ctxt_frame_typed" ``:smallStep$ctxt_frame``;
val _ = (print "ctxt_typed=Type ctxt = ");
  print (type_to_string (Parse.Type [QUOTE ":smallStep$ctxt"])); print "\n";
val _ = (print "small_state_typed=Type small_state = ");
  print (type_to_string (Parse.Type [QUOTE ":'a smallStep$small_state"]));
  print "\n";
val _ = emitDatatype "e_step_result_typed" ``:'a smallStep$e_step_result``;
val _ = emit "push_def_typed" smallStepTheory.push_def;
val _ = emit "return_def_typed" smallStepTheory.return_def;
val _ = emit "application_def_typed" smallStepTheory.application_def;
val _ = emit "continue_def_typed" smallStepTheory.continue_def;
val _ = emit "e_step_def_typed" smallStepTheory.e_step_def;
val _ = emit "e_step_reln_def_typed" smallStepTheory.e_step_reln_def;
val _ = emit "small_eval_def_typed" smallStepTheory.small_eval_def;
val _ = emit "e_diverges_def_typed" smallStepTheory.e_diverges_def;
val _ = emitDatatype "decl_eval_typed" ``:smallStep$decl_eval``;
val _ = (print "small_decl_state_typed=Type small_decl_state = ");
  print (type_to_string (Parse.Type [QUOTE ":'a smallStep$small_decl_state"]));
  print "\n";
val _ = emitDatatype "decl_step_result_typed"
  ``:'a smallStep$decl_step_result``;
val _ = emit "decl_continue_def_typed" smallStepTheory.decl_continue_def;
val _ = emit "decl_step_def_typed" smallStepTheory.decl_step_def;
val _ = emit "decl_step_reln_def_typed" smallStepTheory.decl_step_reln_def;
val _ = emit "small_eval_dec_def_typed" smallStepTheory.small_eval_dec_def;
val _ = emit "small_decl_diverges_def_typed"
  smallStepTheory.small_decl_diverges_def;

(* The expression-level step_n_cml/is_halt_cml/step_to_halt_cml definitions are
   shadowed by the later allow_rebind declaration-level definitions, so the
   exported theory has no constants for them.  Replay their literal source
   clauses with typed bound function variables to capture the inferred types. *)
val _ = replay "step_n_cml_expr_def_typed"
  "(!(f :num -> 'a smallStep$e_step_result -> 'a smallStep$e_step_result)
     (e :'a smallStep$e_step_result). f 0 e = e) /\\ \
   \(!(f :num -> 'a smallStep$e_step_result -> 'a smallStep$e_step_result)
      (st :'a smallStep$small_state) (n :num).
      f (SUC n) (smallStep$Estep st) = f n (smallStep$e_step st)) /\\ \
   \(!(f :num -> 'a smallStep$e_step_result -> 'a smallStep$e_step_result)
      (v :num) (e :'a smallStep$e_step_result). f (SUC v) e = e)";
val _ = replay "is_halt_cml_expr_def_typed"
  "(!(h :'a smallStep$e_step_result -> bool) (env :v sem_env)
     (st_ffi :(v store # 'a ffi_state)) (v :v).
     h (smallStep$Estep (env, st_ffi, smallStep$Val v, [])) = T) /\\ \
   \(!(h :'a smallStep$e_step_result -> bool) (env :v sem_env)
     (st_ffi :(v store # 'a ffi_state)) (v :v).
     h (smallStep$Estep (env, st_ffi, smallStep$Exn v, [])) = T) /\\ \
   \(!(h :'a smallStep$e_step_result -> bool) (a :abort).
     h (smallStep$Eabort a) = T) /\\ \
   \(!(h :'a smallStep$e_step_result -> bool) (e :'a smallStep$e_step_result).
     h e = F)";
val _ = replay "step_to_halt_cml_def_typed"
  "(!(f :num -> 'a smallStep$e_step_result -> 'a smallStep$e_step_result) (h :'a smallStep$e_step_result -> bool) (g :'a smallStep$e_step_result -> 'a smallStep$e_step_result option) (e :'a smallStep$e_step_result). g e = case some n. h (f n e) of NONE => NONE | SOME n => SOME (f n e))";
val _ = emit "step_n_cml_def_exported_typed"
  itree_semanticsPropsTheory.step_n_cml_def;
val _ = emit "is_halt_cml_def_exported_typed"
  itree_semanticsPropsTheory.is_halt_cml_def;
val _ = emit "dstep_to_halt_cml_def_typed"
  itree_semanticsPropsTheory.dstep_to_halt_cml_def;
val _ = emit "result_rel_rules_typed"
  itree_semanticsPropsTheory.result_rel_rules;
val _ = emit "ctxt_frame_rel_rules_typed"
  itree_semanticsPropsTheory.ctxt_frame_rel_rules;
val _ = emit "step_result_rel_rules_typed"
  itree_semanticsPropsTheory.step_result_rel_rules;
val _ = emit "dstate_rel_def_typed"
  itree_semanticsPropsTheory.dstate_rel_def;
val _ = emit "deval_rel_rules_typed"
  itree_semanticsPropsTheory.deval_rel_rules;
val _ = emit "dstep_result_rel_rules_typed"
  itree_semanticsPropsTheory.dstep_result_rel_rules;
val _ = emit "ctxt_rel_def_typed" itree_semanticsPropsTheory.ctxt_rel_def;
val _ = emit "trace_prefix_def_typed"
  itree_semanticsPropsTheory.trace_prefix_def;
val _ = emit "is_Effi_def_primitive_typed"
  itree_semanticsPropsTheory.is_Effi_def_primitive;
val _ = emit "is_Dffi_def_primitive_typed"
  itree_semanticsPropsTheory.is_Dffi_def_primitive;
val _ = emit "is_Effi_def_typed" itree_semanticsPropsTheory.is_Effi_def;
val _ = emit "is_Dffi_def_typed" itree_semanticsPropsTheory.is_Dffi_def;
val _ = emit "get_ffi_def_typed" itree_semanticsPropsTheory.get_ffi_def;
val _ = emit "dget_ffi_def_typed" itree_semanticsPropsTheory.dget_ffi_def;
val _ = emit "application_ffi_unchanged_typed"
  smallStepPropsTheory.application_ffi_unchanged;
val _ = emit "io_events_mono_decl_step_typed"
  smallStepPropsTheory.io_events_mono_decl_step;
val _ = emit "step_n_same_typed" itree_semanticsPropsTheory.step_n_same;
val _ = emit "step_result_rel_not_Effi_typed"
  itree_semanticsPropsTheory.step_result_rel_not_Effi;
val _ = emit "dstep_result_rel_not_Dffi_typed"
  itree_semanticsPropsTheory.dstep_result_rel_not_Dffi;
val _ = emit "trace_prefix_Div_typed"
  itree_semanticsPropsTheory.trace_prefix_Div;
val _ = emit "step_n_alt_def_typed"
  itree_semanticsPropsTheory.step_n_alt_def;
val _ = emit "step_n_add_typed" itree_semanticsPropsTheory.step_n_add;
val _ = emit "lprefix_lub_SING_typed"
  itree_semanticsPropsTheory.lprefix_lub_SING;
val _ = emit "lprefix_lub_LNIL_typed"
  itree_semanticsPropsTheory.lprefix_lub_LNIL;
val _ = emit "lprefix_lub_LCONS_typed"
  itree_semanticsPropsTheory.lprefix_lub_LCONS;
val _ = emit "lprefix_lub_LTL_typed"
  itree_semanticsPropsTheory.lprefix_lub_LTL;
val _ = emit "cml_application_thm_typed"
  itree_semanticsPropsTheory.cml_application_thm;
val _ = emit "application_not_Estuck_typed"
  itree_semanticsPropsTheory.application_not_Estuck;
val _ = emit "e_step_to_Estuck_typed"
  itree_semanticsPropsTheory.e_step_to_Estuck;
val _ = emit "step_n_cml_eq_Dstep_typed"
  itree_semanticsPropsTheory.step_n_cml_eq_Dstep;
val _ = emit "step_n_cml_alt_def_typed"
  itree_semanticsPropsTheory.step_n_cml_alt_def;
val _ = emit "step_n_cml_add_typed"
  itree_semanticsPropsTheory.step_n_cml_add;
val _ = emit "is_halt_cml_step_n_cml_eq_typed"
  itree_semanticsPropsTheory.is_halt_cml_step_n_cml_eq;
val _ = emit "decl_step_reln_eq_step_n_cml_typed"
  itree_semanticsPropsTheory.decl_step_reln_eq_step_n_cml;
val _ = emit "small_eval_dec_eq_step_n_cml_typed"
  itree_semanticsPropsTheory.small_eval_dec_eq_step_n_cml;
val _ = emit "dec_diverges_eq_step_to_halt_cml_typed"
  itree_semanticsPropsTheory.dec_diverges_eq_step_to_halt_cml;
val _ = emit "trace_prefix_prefix_typed"
  itree_semanticsPropsTheory.trace_prefix_prefix;
val _ = emit "lprefix_chain_trace_prefix_typed"
  itree_semanticsPropsTheory.lprefix_chain_trace_prefix;
val _ = emit "trace_prefix_SOME_mono_typed"
  itree_semanticsPropsTheory.trace_prefix_SOME_mono;
val _ = emit "trace_prefix_NONE_mono_typed"
  itree_semanticsPropsTheory.trace_prefix_NONE_mono;
val _ = emit "io_events_mono_step_n_cml_typed"
  itree_semanticsPropsTheory.io_events_mono_step_n_cml;
val _ = emit "step_n_cml_preserved_FFI_typed"
  itree_semanticsPropsTheory.step_n_cml_preserved_FFI;
val _ = emit "is_halt_step_n_eq_typed"
  itree_semanticsPropsTheory.is_halt_step_n_eq;
val _ = emit "application_thm_typed"
  itree_semanticsPropsTheory.application_thm;
val _ = emit "application_FFI_results_typed"
  itree_semanticsPropsTheory.application_FFI_results;
val _ = emit "application_eq_Effi_fields_typed"
  itree_semanticsPropsTheory.application_eq_Effi_fields;
val _ = emit "application_not_Edone_typed"
  itree_semanticsPropsTheory.application_not_Edone;
val _ = emit "estep_to_Edone_typed"
  itree_semanticsPropsTheory.estep_to_Edone;
val _ = emit "dstep_to_Ddone_typed"
  itree_semanticsPropsTheory.dstep_to_Ddone;
val _ = emit "is_halt_step_n_const_typed"
  itree_semanticsPropsTheory.is_halt_step_n_const;
val _ = emit "is_halt_step_n_min_typed"
  itree_semanticsPropsTheory.is_halt_step_n_min;
val _ = emit "step_until_halt_take_step_typed"
  itree_semanticsPropsTheory.step_until_halt_take_step;
val _ = emit "cml_itree_unfold_err_typed"
  itree_semanticsPropsTheory.cml_itree_unfold_err;
val _ = emit "interp_typed" itree_semanticsPropsTheory.interp;
val _ = emit "trace_prefix_interp_typed"
  itree_semanticsPropsTheory.trace_prefix_interp;
