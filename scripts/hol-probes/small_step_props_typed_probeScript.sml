(* Typed captures for smallStepPropsScript.sml. *)
load "preamble";
load "smallStepPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "smallStepProps", Name = name} of
    NONE => raise Fail (label ^ " is not exported by smallStepProps")
  | SOME (th, _) => show label th;

fun emitType label term =
  (print (label ^ "=");
   print (type_to_string (type_of (Parse.Term [QUOTE term])));
   print "\n");

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]);
   print "\n");

val _ = emit "application_thm_typed" "application_thm";
val _ = replay "list_end_case_typed"
  "!(l :'a list). l = ([] :'a list) \\/ ?x (l':'a list). l = l' ++ [x]";
val _ = emit "small_eval_prefix_typed" "small_eval_prefix";
val _ = emit "e_single_step_add_ctxt_typed" "e_single_step_add_ctxt";
val _ = emit "e_single_error_add_ctxt_typed" "e_single_error_add_ctxt";
val _ = emit "e_single_error_add_ctxt_optimise_typed"
  "e_single_error_add_ctxt_optimise";
val _ = replay "e_step_add_ctxt_help_typed"
  "!(st1 :v sem_env # (v store_v list # 'ffi ffi_state) # exp_val_exn # (ctxt) list) \
   \ (st2 :v sem_env # (v store_v list # 'ffi ffi_state) # exp_val_exn # (ctxt) list). \
   \ e_step_reln^* st1 st2 ==> \
   \ !s1 env1 e1 c1 s2 env2 e2 c2 c'. \
   \   (st1 = (env1,s1,e1,c1)) /\\ (st2 = (env2,s2,e2,c2)) ==> \
   \   e_step_reln^* (env1,s1,e1,c1++c') (env2,s2,e2,c2++c')";
val _ = emit "e_step_add_ctxt_typed" "e_step_add_ctxt";
val _ = emit "e_step_raise_lemma_typed" "e_step_raise_lemma";
val _ = emit "small_eval_err_add_ctxt_typed" "small_eval_err_add_ctxt";
val _ = replay "small_eval_err_add_ctxt_original_typed"
  "!s env e c err c' s'. \
   \ EVERY (\\c. (¬?pes env. c = (Chandle () pes, env))) c' \
   \   ==> small_eval env s e c (s', Rerr err) \
   \   ==> small_eval env s e (c++c') (s', Rerr err)";
val _ = emit "small_eval_raise_typed" "small_eval_raise";
val _ = emit "small_eval_handle_typed" "small_eval_handle";
val _ = emit "small_eval_con_typed" "small_eval_con";
val _ = emit "small_eval_app_typed" "small_eval_app";
val _ = emit "small_eval_log_typed" "small_eval_log";
val _ = emit "small_eval_if_typed" "small_eval_if";
val _ = emit "small_eval_match_typed" "small_eval_match";
val _ = emit "small_eval_let_typed" "small_eval_let";
val _ = emit "small_eval_letrec_typed" "small_eval_letrec";
val _ = emit "small_eval_tannot_typed" "small_eval_tannot";
val _ = emit "small_eval_lannot_typed" "small_eval_lannot";
val _ = emitType "small_eval_list_type_typed" "smallStepProps$small_eval_list";
val _ = emit "small_eval_list_rules_typed" "small_eval_list_rules";
val _ = emit "small_eval_list_cases_typed" "small_eval_list_cases";
val _ = emit "small_eval_list_length_typed" "small_eval_list_length";
val _ = emit "small_eval_list_step_typed" "small_eval_list_step";
val _ = emit "small_eval_list_err_typed" "small_eval_list_err";
val _ = emit "small_eval_list_terr_typed" "small_eval_list_terr";
val _ = emitType "small_eval_match_ind_type_typed"
  "smallStepProps$small_eval_match";
val _ = emit "small_eval_match_rules_typed" "small_eval_match_rules";
val _ = emit "small_eval_match_cases_typed" "small_eval_match_cases";
val _ = emit "alt_small_eval_def_typed" "alt_small_eval_def";
val _ = emit "small_eval_match_thm_typed" "small_eval_match_thm";
val _ = emit "small_eval_opapp_err_typed" "small_eval_opapp_err";
val _ = emit "small_eval_app_err_typed" "small_eval_app_err";
val _ = emit "small_eval_app_err_more_typed" "small_eval_app_err_more";
val _ = emit "step_e_not_timeout_typed" "step_e_not_timeout";
val _ = emit "small_eval_list_not_timeout_typed" "small_eval_list_not_timeout";
val _ = emit "small_eval_list_app_type_error_typed"
  "small_eval_list_app_type_error";
val _ = emit "small_eval_list_app_error_typed" "small_eval_list_app_error";
val _ = emitType "e_step_to_match_type_typed"
  "smallStepProps$e_step_to_match";
val _ = emit "e_step_to_match_rules_typed" "e_step_to_match_rules";
val _ = emit "e_step_to_match_cases_typed" "e_step_to_match_cases";
val _ = emit "e_step_to_match_Cmat_typed" "e_step_to_match_Cmat";
val _ = emit "e_step_to_Con_typed" "e_step_to_Con";
val _ = emit "e_step_to_App_mid_typed" "e_step_to_App_mid";
val _ = emit "small_eval_list_Rval_APPEND_typed"
  "small_eval_list_Rval_APPEND";
val _ = emit "e_step_over_App_Opapp_typed" "e_step_over_App_Opapp";
val _ = emit "untyped_safety_exp_step_typed" "untyped_safety_exp_step";
val _ = emit "small_exp_safety1_typed" "small_exp_safety1";
val _ = emit "small_exp_safety2_typed" "small_exp_safety2";
val _ = emit "untyped_safety_exp_typed" "untyped_safety_exp";
val _ = emit "small_eval_decs_determ_typed" "small_eval_decs_determ";
val _ = emit "small_decl_total_typed" "small_decl_total";
val _ = emit "extend_dec_env_empty_dec_env_typed"
  "extend_dec_env_empty_dec_env";
val _ = emit "collapse_env_def_typed" "collapse_env_def";
val _ = emit "collapse_env_APPEND_typed" "collapse_env_APPEND";
val _ = emit "extend_collapse_env_typed" "extend_collapse_env";
val _ = emit "collapse_env_unchanged_typed" "collapse_env_unchanged";
val _ = emit "collapse_env_split_typed" "collapse_env_split";
val _ = emit "collapse_env_APPEND_alt_typed" "collapse_env_APPEND_alt";
val _ = emit "small_eval_dec_prefix_typed" "small_eval_dec_prefix";
val _ = emit "decl_step_ctxt_weaken_Dstep_typed"
  "decl_step_ctxt_weaken_Dstep";
val _ = emit "decl_step_ctxt_weaken_Dabort_typed"
  "decl_step_ctxt_weaken_Dabort";
val _ = emit "decl_step_ctxt_weaken_Draise_typed"
  "decl_step_ctxt_weaken_Draise";
val _ = emit "decl_step_ctxt_weaken_err_typed"
  "decl_step_ctxt_weaken_err";
val _ = emit "RTC_decl_step_reln_ctxt_weaken_typed"
  "RTC_decl_step_reln_ctxt_weaken";
val _ = emit "decl_step_to_Draise_typed" "decl_step_to_Draise";
val _ = emit "e_step_reln_decl_step_reln_typed"
  "e_step_reln_decl_step_reln";
val _ = emit "small_eval_decs_Rval_Dmod_lemma_typed"
  "small_eval_decs_Rval_Dmod_lemma";
val _ = emit "small_eval_decs_Rval_Dmod_typed"
  "small_eval_decs_Rval_Dmod";
val _ = emit "small_eval_decs_Rerr_Dmod_lemma_typed"
  "small_eval_decs_Rerr_Dmod_lemma";
val _ = emit "small_eval_decs_Rerr_Dmod_typed"
  "small_eval_decs_Rerr_Dmod";
val _ = emit "small_eval_decs_Rval_Dlocal_lemma_1_typed"
  "small_eval_decs_Rval_Dlocal_lemma_1";
val _ = emit "small_eval_decs_Rval_Dlocal_lemma_2_typed"
  "small_eval_decs_Rval_Dlocal_lemma_2";
val _ = emit "small_eval_decs_Rval_Dlocal_typed"
  "small_eval_decs_Rval_Dlocal";
val _ = emit "small_eval_decs_Rerr_Dlocal_lemma_1_typed"
  "small_eval_decs_Rerr_Dlocal_lemma_1";
val _ = emit "small_eval_decs_Rerr_Dlocal_lemma_2_typed"
  "small_eval_decs_Rerr_Dlocal_lemma_2";
val _ = emit "small_eval_decs_Rerr_Dlocal_typed"
  "small_eval_decs_Rerr_Dlocal";
val _ = emit "small_decl_diverges_prefix_typed"
  "small_decl_diverges_prefix";
val _ = emit "small_decl_diverges_suffix_typed"
  "small_decl_diverges_suffix";
val _ = replay "small_decl_diverges_ExpVal_lemma_typed"
  "!benv (st :'ffi state) env ev cs locs p dcs b. \
   \ (decl_step_reln benv)꙳ (st,ExpVal env ev cs locs p,dcs) b /\\ \
   \ (∀res. (e_step_reln꙳ (env,(st.refs,st.ffi),ev,cs) res ==> \
   \   ∃res'. e_step_reln res res')) \
   \ ==> ∃c. decl_step_reln benv b c";
val _ = emit "small_decl_diverges_ExpVal_typed"
  "small_decl_diverges_ExpVal";
val _ = emit "decl_step_to_Dmod_typed" "decl_step_to_Dmod";
val _ = emit "decl_step_to_Dlocal_global_typed"
  "decl_step_to_Dlocal_global";
val _ = emit "decl_step_to_Dlocal_local_typed"
  "decl_step_to_Dlocal_local";
val _ = emit "decl_step_ignore_clock_typed" "decl_step_ignore_clock";
val _ = emit "RTC_decl_step_reln_ignore_clock_typed"
  "RTC_decl_step_reln_ignore_clock";
val _ = emit "io_events_mono_e_step_typed" "io_events_mono_e_step";
val _ = emit "RTC_e_step_reln_io_events_mono_typed"
  "RTC_e_step_reln_io_events_mono";
val _ = emit "RTC_decl_step_reln_io_events_mono_typed"
  "RTC_decl_step_reln_io_events_mono";
val _ = emit "lprefix_chain_RTC_decl_step_reln_typed"
  "lprefix_chain_RTC_decl_step_reln";
