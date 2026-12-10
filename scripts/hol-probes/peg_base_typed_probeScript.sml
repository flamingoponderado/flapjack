(* Typed captures for the generic PEG carriers and result helpers of
   `pegScript.sml` (`pegTheory` is built in the HOL installation). *)
load "pegTheory";
open HolKernel Parse boolLib bossLib;
open pegTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = dt_label "pegsym_typed" "pegsym";
val _ = dt_label "peg_typed" "peg";
val _ = dt_label "pegresult_typed" "pegresult";

val _ = emit "isSuccess_def_typed" pegTheory.isSuccess_def;
val _ = emit "isFailure_def_typed" pegTheory.isFailure_def;
val _ = emit "resultmap_def_typed" pegTheory.resultmap_def;
val _ = emit "MAXerr_def_typed" pegTheory.MAXerr_def;
val _ = emit "optmax_def_typed" pegTheory.optmax_def;
val _ = emit "sloc_def_typed" pegTheory.sloc_def;
val _ = emit "resultmap_EQ_Success_typed" pegTheory.resultmap_EQ_Success;
val _ = emit "resultmap_EQ_Failure_typed" pegTheory.resultmap_EQ_Failure;
val _ = emit "resultmap_I_typed" pegTheory.resultmap_I;
val _ = emit "sloc_thm_typed" pegTheory.sloc_thm;
val _ = emit "peg_eval_typed" pegTheory.peg_eval_rules;
val _ = emit "peg_eval_list_typed" pegTheory.peg_eval_list;
val _ = emit "peg0_typed" pegTheory.peg0_rules;
val _ = emit "peggt0_typed" pegTheory.peg0_rules;
val _ = emit "pegfail_typed" pegTheory.peg0_rules;
val _ = emit "wfpeg_typed" pegTheory.wfpeg_rules;
val _ = emit "pegf_def_typed" pegTheory.pegf_def;
val _ = emit "ignoreL_def_typed" pegTheory.ignoreL_def;
val _ = emit "ignoreR_def_typed" pegTheory.ignoreR_def;
val _ = emit "choicel_def_typed" pegTheory.choicel_def;
val _ = emit "checkAhead_def_typed" pegTheory.checkAhead_def;

val _ = emit "subexprs_def_typed" pegTheory.subexprs_def;
val _ = emit "Gexprs_def_typed" pegTheory.Gexprs_def;
val _ = emit "wfG_def_typed" pegTheory.wfG_def;
val _ = emit "subexprs_included_typed" pegTheory.subexprs_included;
val _ = emit "start_IN_Gexprs_typed" pegTheory.start_IN_Gexprs;
val _ = emit "IN_subexprs_TRANS_typed" pegTheory.IN_subexprs_TRANS;
val _ = emit "peg_eval_seq_SOME_typed" pegTheory.peg_eval_seq_SOME;
val _ = emit "peg_eval_seq_NONE_typed" pegTheory.peg_eval_seq_NONE;
val _ = emit "peg_eval_tok_NONE_typed" pegTheory.peg_eval_tok_NONE;
val _ = emit "peg_eval_tok_SOME_typed" pegTheory.peg_eval_tok_SOME;
val _ = emit "peg_eval_empty_typed" pegTheory.peg_eval_empty;
val _ = emit "peg_eval_NT_SOME_typed" pegTheory.peg_eval_NT_SOME;
val _ = emit "peg_eval_choice_typed" pegTheory.peg_eval_choice;
val _ = emit "peg_eval_choicel_NIL_typed" pegTheory.peg_eval_choicel_NIL;
val _ = emit "peg_eval_choicel_CONS_typed" pegTheory.peg_eval_choicel_CONS;
val _ = emit "peg_eval_rpt_typed" pegTheory.peg_eval_rpt;
val _ = emit "pegfail_empty_typed" pegTheory.pegfail_empty;
val _ = emit "peg0_empty_typed" pegTheory.peg0_empty;
val _ = emit "peg0_not_typed" pegTheory.peg0_not;
val _ = emit "peg0_choice_typed" pegTheory.peg0_choice;
val _ = emit "peg0_choicel_typed" pegTheory.peg0_choicel;
val _ = emit "peg0_seq_typed" pegTheory.peg0_seq;
val _ = emit "peg0_tok_typed" pegTheory.peg0_tok;
val _ = emit "peg0_pegf_typed" pegTheory.peg0_pegf;
val _ = emit "peg0_error_typed" pegTheory.peg0_error;
val _ = emit "UNCURRY_Failure_EQ_Success_typed" pegTheory.UNCURRY_Failure_EQ_Success;
val _ = emit "FORALL_result_typed" pegTheory.FORALL_result;
val _ = emit "EXISTS_result_typed" pegTheory.EXISTS_result;
val _ = emit "IS_PREFIX_MEM_typed" pegTheory.IS_PREFIX_MEM;
val _ = emit "Gexprs_subexprs_typed" pegTheory.Gexprs_subexprs;
val _ = emit "IN_Gexprs_E_typed" pegTheory.IN_Gexprs_E;
val _ = emit "peg_deterministic_typed" pegTheory.peg_deterministic;
val _ = emit "peg_eval_suffix_typed" pegTheory.peg_eval_suffix;
val _ = emit "peg_eval_suffix_cons_typed" pegTheory.peg_eval_suffix';
val _ = emit "peg_eval_list_suffix_cons_typed" pegTheory.peg_eval_list_suffix';
val _ = emit "lemma4_1a_typed" pegTheory.lemma4_1a;
val _ = emit "peg_badrpt_typed" pegTheory.peg_badrpt;
val _ = emit "peg_eval_total_typed" pegTheory.peg_eval_total;
