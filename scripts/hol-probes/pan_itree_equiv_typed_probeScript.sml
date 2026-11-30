(* Typed captures for every declaration of pan_itreeEquivProof, the
   functional-vs-itree equivalence proof (issue #949).  The theory is built in
   the pinned CakeML tree; see scripts/hol-probes/README.md. *)
load "preamble";
load "pan_itreeEquivProofTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open pan_itreeEquivProofTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "evaluate_invariant_oracle_typed"
  (prove(``∀p t res st. evaluate (p,t) = (res,st) ⇒ st.ffi.oracle = t.ffi.oracle``,
         metis_tac [panPropsTheory.evaluate_invariants]));
val _ = emit "explode_eq_implode_typed"
  (prove(``∀x y. explode x = y ⇔ x = implode y``, rpt Cases >> simp []));
val _ = emit "nondiv_evaluate_typed" pan_itreeEquivProofTheory.nondiv_evaluate;
val _ = emit "nondiv_evaluate_alt_typed"
  pan_itreeEquivProofTheory.nondiv_evaluate';
val _ = emit "evaluate_imp_nondiv_typed"
  pan_itreeEquivProofTheory.evaluate_imp_nondiv;
val _ = emit "nondiv_not_timeout_typed"
  pan_itreeEquivProofTheory.nondiv_not_timeout;
val _ = emit "nondiv_imp_evaluate_typed"
  pan_itreeEquivProofTheory.nondiv_imp_evaluate;
val _ = emit "nondiv_imp_evaluate_alt_typed"
  pan_itreeEquivProofTheory.nondiv_imp_evaluate';
val _ = emit "div_imp_timeout_typed" pan_itreeEquivProofTheory.div_imp_timeout;
val _ = emit "evaluate_nondiv_trace_eq_typed"
  pan_itreeEquivProofTheory.evaluate_nondiv_trace_eq;
val _ = emit "nondiv_timeout_add_clock_typed"
  pan_itreeEquivProofTheory.nondiv_timeout_add_clock;
val _ = emit "timeout_div_LPREFIX_typed"
  pan_itreeEquivProofTheory.timeout_div_LPREFIX;
val _ = emit "not_less_opt_lemma_typed"
  pan_itreeEquivProofTheory.not_less_opt_lemma;
val _ = emit "mrec_Ret_evaluate_typed"
  pan_itreeEquivProofTheory.mrec_Ret_evaluate;
val _ = emit "LFINITE_LAPPEND_EQ_NIL_typed"
  pan_itreeEquivProofTheory.LFINITE_LAPPEND_EQ_NIL;
val _ = emit "mrec_FUNPOW_Ret_evaluate_typed"
  pan_itreeEquivProofTheory.mrec_FUNPOW_Ret_evaluate;
val _ = emit "mrec_Vis_no_trace_lemma_typed"
  pan_itreeEquivProofTheory.mrec_Vis_no_trace_lemma;
val _ = emit "evaluate_mrec_FUNPOW_Ret_io_events_typed"
  pan_itreeEquivProofTheory.evaluate_mrec_FUNPOW_Ret_io_events;
val _ = emit "evaluate_mrec_FUNPOW_Ret_typed"
  pan_itreeEquivProofTheory.evaluate_mrec_FUNPOW_Ret;
val _ = emit "mrec_Vis_nondiv_lemma_typed"
  pan_itreeEquivProofTheory.mrec_Vis_nondiv_lemma;
val _ = emit "div_no_trace_LNIL_typed"
  pan_itreeEquivProofTheory.div_no_trace_LNIL;
val _ = emit "bounded_trace_eq_typed"
  pan_itreeEquivProofTheory.bounded_trace_eq;
val _ = emit "evaluate_behaviour_def_typed"
  pan_itreeEquivProofTheory.evaluate_behaviour_def;
val _ = emit "itree_behaviour_def_typed"
  pan_itreeEquivProofTheory.itree_behaviour_def;
val _ = emit "evaluate_to_itree_typed"
  pan_itreeEquivProofTheory.evaluate_to_itree;
