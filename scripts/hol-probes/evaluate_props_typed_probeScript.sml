(* Typed source declarations for evaluateProps (task 148). *)
load "preamble";
load "evaluatePropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble evaluatePropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="evaluateProps",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by evaluateProps")
  | SOME (th,_) => show label th;

fun emit_from label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype of evaluateProps")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = emit "evaluate_nil_typed" "evaluate_nil";
val _ = emit_from "Apps_def_typed" "ast" "Apps_def";
val _ = emit "Apps_append_typed" "Apps_append";
val _ = emit "evaluate_next_type_stamp_mono_typed" "evaluate_next_type_stamp_mono";
val _ = emit "evaluate_next_exn_stamp_mono_typed" "evaluate_next_exn_stamp_mono";
val _ = emit "evaluate_refs_length_mono_typed" "evaluate_refs_length_mono";
val _ = emit "eval_no_eval_simulation_typed" "eval_no_eval_simulation";
val _ = emit "evaluate_length_typed" "evaluate_length";
val _ = emit "evaluate_sing_typed" "evaluate_sing";
val _ = emit "evaluate_decs_cons_typed" "evaluate_decs_cons";
val _ = emit "evaluate_decs_append_typed" "evaluate_decs_append";
val _ = emit "call_FFI_rel_def_typed" "call_FFI_rel_def";
val _ = emit "call_FFI_LENGTH_typed" "call_FFI_LENGTH";
val _ = emit "call_FFI_rel_consts_typed" "call_FFI_rel_consts";
val _ = emit "RTC_call_FFI_rel_consts_typed" "RTC_call_FFI_rel_consts";
val _ = emit "io_events_mono_def_typed" "io_events_mono_def";
val _ = emit "io_events_mono_refl_typed" "io_events_mono_refl";
val _ = emit "io_events_mono_trans_typed" "io_events_mono_trans";
val _ = emit "io_events_mono_antisym_typed" "io_events_mono_antisym";
val _ = emit "call_FFI_rel_io_events_mono_typed" "call_FFI_rel_io_events_mono";
val _ = emit "do_app_call_FFI_rel_typed" "do_app_call_FFI_rel";
val _ = emit "do_app_io_events_mono_typed" "do_app_io_events_mono";
val _ = emit "pmatch_not_type_error_EQ_typed" "pmatch_not_type_error_EQ";
val _ = emit "do_app_ffi_mono_typed" "do_app_ffi_mono";
val _ = emit "do_app_ffi_unchanged_eval_typed" "do_app_ffi_unchanged";
val _ = emit "do_app_SOME_ffi_same_oracle_state_typed" "do_app_SOME_ffi_same_oracle_state";
val _ = emit "evaluate_call_FFI_rel_typed" "evaluate_call_FFI_rel";
val _ = emit "evaluate_io_events_mono_typed" "evaluate_io_events_mono";
val _ = emit "evaluate_call_FFI_rel_imp_typed" "evaluate_call_FFI_rel_imp";
val _ = emit "evaluate_decs_call_FFI_rel_imp_typed" "evaluate_decs_call_FFI_rel_imp";
val _ = emit "evaluate_history_irrelevance_typed" "evaluate_history_irrelevance";
val _ = emit "evaluate_add_history_typed" "evaluate_add_history";
val _ = emit "evaluate_io_events_mono_imp_typed" "evaluate_io_events_mono_imp";
val _ = emit "is_clock_io_mono_def_typed" "is_clock_io_mono_def";
val _ = emit "is_clock_io_mono_return_typed" "is_clock_io_mono_return";
val _ = emit "is_clock_io_mono_err_typed" "is_clock_io_mono_err";
val _ = emit "is_clock_io_mono_cong_typed" "is_clock_io_mono_cong";
val _ = emit "is_clock_io_mono_extra_typed" "is_clock_io_mono_extra";
val _ = emit "is_clock_io_mono_extra_mono_typed" "is_clock_io_mono_extra_mono";
val _ = emit "adj_clock_def_typed" "adj_clock_def";
val _ = emit "dec_inc_clock_typed" "dec_inc_clock";
val _ = emit "is_clock_io_mono_check_typed" "is_clock_io_mono_check";
val _ = emit "is_clock_io_mono_bind_typed" "is_clock_io_mono_bind";
val _ = emit "do_app_refs_length_typed" "do_app_refs_length";
val _ = emit "is_clock_io_mono_do_app_simple_typed" "is_clock_io_mono_do_app_simple";
val _ = emit "is_clock_io_mono_acc_safe_typed" "is_clock_io_mono_acc_safe";
val _ = emit "is_clock_io_mono_if_safe_typed" "is_clock_io_mono_if_safe";
val _ = emit "is_clock_io_mono_option_case_safe_typed" "is_clock_io_mono_option_case_safe";
val _ = emit "is_clock_io_mono_match_case_safe_typed" "is_clock_io_mono_match_case_safe";
val _ = emit "is_clock_io_mono_match_case_pair_safe_typed" "is_clock_io_mono_match_case_pair_safe";
val _ = emit "is_clock_io_mono_evaluate_typed" "is_clock_io_mono_evaluate";
val _ = emit "is_clock_io_mono_evaluate_decs_typed" "is_clock_io_mono_evaluate_decs";
val _ = emit "evaluate_add_to_clock_typed" "evaluate_add_to_clock";
val _ = emit "evaluate_match_add_to_clock_typed" "evaluate_match_add_to_clock";
val _ = emit "evaluate_decs_add_to_clock_typed" "evaluate_decs_add_to_clock";
val _ = emit "evaluate_add_to_clock_io_events_mono_typed" "evaluate_add_to_clock_io_events_mono";
val _ = emit "evaluate_decs_add_to_clock_io_events_mono_typed" "evaluate_decs_add_to_clock_io_events_mono";
val _ = emit "evaluate_decs_ffi_mono_clock_typed" "evaluate_decs_ffi_mono_clock";
val _ = emit "evaluate_decs_clock_determ_typed" "evaluate_decs_clock_determ";
val _ = emit "list_result_eq_Rval_typed" "list_result_eq_Rval";
val _ = emit "list_result_eq_Rerr_typed" "list_result_eq_Rerr";
val _ = emit "list_result_inj_typed" "list_result_inj";
val _ = emit "dest_IO_event_def_typed" "dest_IO_event_def";
val _ = emit "evaluate_decs_nil_typed" "evaluate_decs_nil";
val _ = emit "pair_CASE_eq_forall_typed" "pair_CASE_eq_forall";
val _ = emit "result_rel_list_result_typed" "result_rel_list_result";
val _ = emit "can_pmatch_all_EVERY_typed" "can_pmatch_all_EVERY";
val _ = emit "same_type_trans_typed" "same_type_trans";
val _ = emit "combine_dec_result_eq_Rerr_typed" "combine_dec_result_eq_Rerr";
val _ = emit "same_type_sym_typed" "same_type_sym";
val _ = emit "evaluate_match_list_result_typed" "evaluate_match_list_result";
val _ = emit "is_clock_io_mono_set_clock_typed" "is_clock_io_mono_set_clock";
val _ = emit "evaluate_set_clock_typed" "evaluate_set_clock";
val _ = emit "evaluate_decs_set_clock_typed" "evaluate_decs_set_clock";
val _ = emit "is_clock_io_mono_minimal_typed" "is_clock_io_mono_minimal";
val _ = emit "evaluate_minimal_clock_typed" "evaluate_minimal_clock";
val _ = emit "evaluate_match_minimal_clock_typed" "evaluate_match_minimal_clock";
val _ = emit "evaluate_cons_typed" "evaluate_cons";
val _ = emit "evaluate_append_typed" "evaluate_append";
val _ = emit "call_FFI_return_unchanged_typed" "call_FFI_return_unchanged";
val _ = emit "evaluate_set_init_clock_typed" "evaluate_set_init_clock";
val _ = emit "evaluate_Apps_Rerr_typed" "evaluate_Apps_Rerr";
val _ = emit "evaluate_Apps_f_err_typed" "evaluate_Apps_f_err";
val _ = emit "evaluate_Apps_Funs_typed" "evaluate_Apps_Funs";
val _ = emit "evaluate_Apps_Funs_timeout_typed" "evaluate_Apps_Funs_timeout";
val _ = emit "evaluate_Apps_typed" "evaluate_Apps";

(* `[local]` theorems are not exported by the theory DB; parse their statements
   from the pinned source text. *)
val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => raise Fail "CAKEML is required";

val source_text =
  let val stream = TextIO.openIn
        (OS.Path.concat (source_cake, "semantics/proofs/evaluatePropsScript.sml"))
      val text = TextIO.inputAll stream
  in TextIO.closeIn stream; text end;

val source_lines = String.fields (fn c => c = #"\n") source_text;

fun strip_leading s =
  Substring.string (Substring.dropl (fn c => c = #" " orelse c = #"\t")
    (Substring.full s));

fun statement_of name =
  let
    fun isHead kw l =
      let val l' = strip_leading l
      in String.isPrefix kw l' andalso
         let val rest = strip_leading (String.extract (l', String.size kw, NONE))
         in String.isPrefix name rest andalso
            (String.size rest = String.size name orelse
             let val c = String.sub (rest, String.size name)
             in not (Char.isAlphaNum c) andalso c <> #"_" end)
         end
      end
    fun scan [] = raise Fail ("missing declaration " ^ name)
      | scan (l :: rest) =
          if isHead "Theorem" l then ("Proof", rest)
          else if isHead "Definition" l then ("End", rest)
          else scan rest
    val (stop, body) = scan source_lines
    fun take [] = []
      | take (l :: rest) =
          if String.isPrefix stop (strip_leading l) then [] else l :: take rest
    val stmt = String.concatWith "\n" (take body)
  in
    if String.size stmt = 0 then raise Fail ("empty statement " ^ name)
    else Parse.Term [QUOTE stmt]
  end;

fun capture label name =
  (print (label ^ "="); print_term (statement_of name); print "\n");

val _ = capture "add_lemma_source_statement_typed" "add_lemma";
val _ = capture "with_clock_ffi_source_statement_typed" "with_clock_ffi";
val _ = capture "evaluate_decs_call_FFI_rel_source_statement_typed" "evaluate_decs_call_FFI_rel";
