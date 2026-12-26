(* Typed captures for determScript.sml. *)
load "preamble";
load "determTheory";
load "bigStepTheory";
load "smallStepTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label thy name =
  case DB.lookup {Thy = thy, Name = name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th, _) => show label th;

val _ = emit "big_exp_determ_typed" "determ" "big_exp_determ";
val _ = emit "decs_determ_typed" "determ" "decs_determ";
val _ = emit "TC_functional_confluence_typed" "determ"
  "TC_functional_confluence";
val _ = emit "TC_functional_deterministic_typed" "determ"
  "TC_functional_deterministic";
val _ = emit "RTC_functional_confluence_typed" "determ"
  "RTC_functional_confluence";
val _ = emit "RTC_functional_deterministic_typed" "determ"
  "RTC_functional_deterministic";
val _ = let
  val tm = ``!(env :v sem_env) (a :'a state # decl_eval # decl_ctxt)
      (b1 :'a state # decl_eval # decl_ctxt) (b2 :'a state # decl_eval # decl_ctxt).
    decl_step_reln env a b1 /\ decl_step_reln env a b2 ==> b1 = b2``
  in show "decl_step_reln_functional_typed"
    (prove (tm, rw [smallStepTheory.decl_step_reln_def] >> gvs [])) end;
val _ = emit "RTC_decl_step_confl_typed" "determ" "RTC_decl_step_confl";
val _ = emit "RTC_decl_step_determ_typed" "determ" "RTC_decl_step_determ";
val _ = emit "Rerr_to_decl_step_result_def_typed" "determ"
  "Rerr_to_decl_step_result_def";
val _ = emit "small_eval_dec_def_typed" "determ" "small_eval_dec_def";
val _ = emit "small_eval_dec_cases_typed" "determ" "small_eval_dec_cases";
val _ = emit "small_eval_dec_determ_typed" "determ" "small_eval_dec_determ";
