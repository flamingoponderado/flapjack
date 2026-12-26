(* Typed captures for bigSmallEquivScript.sml. *)
load "preamble";
load "bigSmallEquivTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "bigSmallEquiv", Name = name} of
    NONE => raise Fail (label ^ " is not exported by bigSmallEquiv")
  | SOME (th, _) => show label th;

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]);
   print "\n");

val _ = replay "result_cases_typed"
  "!r. \
   \   (?s v. r = (s, Rval v)) ∨ \
   \   (?s v. r = (s, Rerr (Rraise v))) ∨ \
   \   (?s a. r = (s, Rerr (Rabort a)))";
val _ = emit "to_small_st_def_typed" "to_small_st_def";
val _ = emit "to_small_st_with_clock_typed" "to_small_st_with_clock";
val _ = emit "to_small_res_def_typed" "to_small_res_def";
val _ = replay "do_opapp_too_many_typed"
  "!vs'. do_opapp (REVERSE (v''::vs') ++ [v'] ++ [v]) = NONE";
val _ = replay "opClass_op_Force_typed"
  "opClass op Force ⇔ op = ThunkOp ForceThunk";

val s = ``s:'ffi state``;

val _ = emit "big_exp_to_small_exp_typed" "big_exp_to_small_exp";
val _ = emit "evaluate_ctxts_cons_typed" "evaluate_ctxts_cons";
val _ = emit "evaluate_state_app_cons_typed" "evaluate_state_app_cons";
val _ = emit "one_step_backward_typed" "one_step_backward";
val _ = emit "evaluate_ctxts_type_error_typed" "evaluate_ctxts_type_error";
val _ = emit "evaluate_ctxts_type_error_matchable_typed"
  "evaluate_ctxts_type_error_matchable";
val _ = emit "evaluate_list_NIL_typed" "evaluate_list_NIL";
val _ = emit "one_step_backward_type_error_typed"
  "one_step_backward_type_error";
val _ = emit "small_exp_to_big_exp_typed" "small_exp_to_big_exp";
val _ = emit "evaluate_state_no_ctxt_typed" "evaluate_state_no_ctxt";
val _ = emit "evaluate_state_val_no_ctxt_typed" "evaluate_state_val_no_ctxt";
val _ = emit "evaluate_state_val_raise_ctxt_typed"
  "evaluate_state_val_raise_ctxt";
val _ = show "evaluate_change_state_typed"
  (Q.prove (`evaluate a b c d (e,f) ∧ c = c' ∧ e = e' ⇒
    evaluate a b c' d (e',f)`, srw_tac[][] >> srw_tac[][]) |> GEN_ALL);
val _ = emit "small_big_exp_equiv_typed" "small_big_exp_equiv";
val _ = emit "e_diverges_big_clocked_typed" "e_diverges_big_clocked";
val _ = emit "untyped_safety_decs_typed" "untyped_safety_decs";
val _ = emit "untyped_safety_decs_alt_typed" "untyped_safety_decs_alt";
val _ = emit "dec_diverges_big_clocked_typed" "dec_diverges_big_clocked";
val _ = emit "decs_diverges_big_clocked_typed" "decs_diverges_big_clocked";
val _ = emit "big_dec_to_small_dec_typed" "big_dec_to_small_dec";
val _ = emit "dec_diverges_imp_small_decl_diverges_typed"
  "dec_diverges_imp_small_decl_diverges";
val _ = emit "small_big_dec_equiv_typed" "small_big_dec_equiv";
val _ = emit "small_big_decs_equiv_typed" "small_big_decs_equiv";
val _ = emit "small_big_dec_equiv_diverge_typed" "small_big_dec_equiv_diverge";
val _ = emit "small_big_decs_equiv_diverge_typed" "small_big_decs_equiv_diverge";
val _ = emit "big_exp_to_small_exp_timeout_lemma_typed"
  "big_exp_to_small_exp_timeout_lemma";
val _ = emit "big_exp_to_small_exp_timeout_typed"
  "big_exp_to_small_exp_timeout";
val _ = emit "big_dec_to_small_dec_timeout_lemma_typed"
  "big_dec_to_small_dec_timeout_lemma";
val _ = emit "big_dec_to_small_dec_timeout_typed"
  "big_dec_to_small_dec_timeout";
val _ = emit "big_decs_to_small_decs_timeout_typed"
  "big_decs_to_small_decs_timeout";
val _ = replay "combine_dec_result_alt_typed"
  "combine_dec_result env (Rval env') = Rval (env' +++ env) ∧ \
   \combine_dec_result env (Rerr e) = Rerr e";
val _ = replay "evaluate_state_no_ctxt_alt_typed"
  "evaluate_state ck (env,s,Exp e,[]) r ⇔ \
   \∃clk. evaluate ck env (s with clock := clk) e r";
val _ = replay "evaluate_state_val_no_ctxt_alt_typed"
  "evaluate_state ck (env,s,Val e,[]) r ⇔ \
   \∃clk. r = (s with clock := clk, Rval e)";
val _ = emit "evaluate_dec_ctxts_Rerr_typed" "evaluate_dec_ctxts_Rerr";
val _ = emit "combine_dec_result_simps_typed" "combine_dec_result_simps";
val _ = emit "one_step_backward_dec_typed" "one_step_backward_dec";
val _ = emit "small_dec_to_big_dec_typed" "small_dec_to_big_dec";
val _ = emit "evaluate_dec_state_no_ctxt_typed"
  "evaluate_dec_state_no_ctxt";
val _ = emit "evaluate_match_T_total_typed" "evaluate_match_T_total";
val _ = emit "evaluate_ctxt_T_total_typed" "evaluate_ctxt_T_total";
val _ = emit "evaluate_ctxts_T_total_typed" "evaluate_ctxts_T_total";
val _ = emit "evaluate_state_T_total_typed" "evaluate_state_T_total";
val _ = emit "evaluate_dec_ctxt_T_total_typed" "evaluate_dec_ctxt_T_total";
val _ = emit "evaluate_dec_ctxts_T_total_typed" "evaluate_dec_ctxts_T_total";
val _ = emit "evaluate_dec_state_T_total_typed" "evaluate_dec_state_T_total";
val _ = emit "evaluate_ctxt_io_events_mono_typed"
  "evaluate_ctxt_io_events_mono";
val _ = emit "evaluate_ctxts_io_events_mono_typed"
  "evaluate_ctxts_io_events_mono";
val _ = emit "evaluate_state_io_events_mono_typed"
  "evaluate_state_io_events_mono";
val _ = emit "evaluate_dec_ctxt_io_events_mono_typed"
  "evaluate_dec_ctxt_io_events_mono";
val _ = emit "evaluate_dec_ctxts_io_events_mono_typed"
  "evaluate_dec_ctxts_io_events_mono";
val _ = emit "evaluate_dec_state_io_events_mono_typed"
  "evaluate_dec_state_io_events_mono";
val _ = emit "lprefix_chain_evaluate_decs_typed" "lprefix_chain_evaluate_decs";
val _ = emit "lprefix_lub_big_small_typed" "lprefix_lub_big_small";
