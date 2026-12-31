(* Typed source-statement captures for inferCompleteScript.sml. *)
load "preamble";
load "inferPropsTheory";
load "namespacePropsTheory";
load "primTypesTheory";
load "typeSysPropsTheory";
load "semanticPrimitivesTheory";
load "ml_monadBaseTheory";
load "infer_eSoundTheory";
load "envRelTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferTheory inferPropsTheory unifyTheory envRelTheory
  typeSystemTheory primTypesTheory semanticPrimitivesTheory
  typeSysPropsTheory namespacePropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_infer_complete_probe";

val type_pe_determ_canon_def = Define `
  type_pe_determ_canon n tenv tenvE p e ⇔
  !t1 tenv1 t2 tenv2.
    type_p 0 tenv p t1 tenv1 ∧ type_e tenv tenvE e t1 ∧
    EVERY (\(k,t). set_tids_subset (count n) t) tenv1 ∧
    type_p 0 tenv p t2 tenv2 ∧ type_e tenv tenvE e t2 ∧
    EVERY (\(k,t). set_tids_subset (count n) t) tenv2
    ⇒ tenv1 = tenv2`;

val _ = print "generalise_no_uvars_typed=";
val _ = print_term (Parse.Term `
  (!t m n s dbvars.
    check_t dbvars {} t ⇒
    generalise m n s t = (0, s, t)) ∧
  (!ts m n s dbvars.
    EVERY (check_t dbvars {}) ts ⇒
    generalise_list m n s ts = (0, s, ts))`);
val _ = print "\n";

val _ = print "type_pe_determ_canon_infer_e_typed=";
val _ = print_term (Parse.Term `
  !loc ienv p e st st' t t' new_bindings s.
  ALL_DISTINCT (MAP FST new_bindings) ∧
  env_rel_sound FEMPTY ienv tenv Empty ∧
  ienv_ok {} ienv ∧
  start_type_id ≤ ss.next_id ∧
  inf_set_tids_ienv (count ss.next_id) ienv ∧
  infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
  infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
  t_unify st'.subst t t' = SOME s ∧
  type_pe_determ_canon ss.next_id tenv Empty p e
  ⇒
  EVERY (\(n, t). check_t 0 {} (t_walkstar s t)) new_bindings`);
val _ = print "\n";

val _ = print "ap_lemma_typed=";
val _ = print_term (Parse.Term `
  !f. x = y ⇒ f x = f y`);
val _ = print "\n";
