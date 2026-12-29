(* Typed replay captures of the sub_completion lemmas in infer_eSoundScript.sml. *)
load "inferPropsTheory";
load "namespacePropsTheory";
load "primTypesTheory";
load "typeSysPropsTheory";
load "semanticPrimitivesTheory";
load "preamble";
open HolKernel Parse boolLib bossLib;
open preamble inferPropsTheory inferTheory typeSystemTheory primTypesTheory
  semanticPrimitivesTheory unifyTheory typeSysPropsTheory namespacePropsTheory;
val _ = new_theory "flapjack_infer_e_sound_replay";
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val sub_completion_unify_replay = Q.prove(
  `!st t1 t2 s1 n ts s2.
    (t_unify st.subst t1 t2 = SOME s1) ∧
    sub_completion n (st.next_uvar + 1) s1 ts s2
    ⇒
    sub_completion n st.next_uvar st.subst ((t1,t2)::ts) s2`,
  rw [sub_completion_def, pure_add_constraints_def] >>
  full_simp_tac (srw_ss()++ARITH_ss) [SUBSET_DEF, count_add1]);
val _ = show "sub_completion_unify_typed" sub_completion_unify_replay;

val sub_completion_unify2_replay = Q.prove(
  `!t1 t2 s1 ts s2 n s3 next_uvar.
    (t_unify s1 t1 t2 = SOME s2) ∧
    sub_completion n next_uvar s2 ts s3
    ⇒
    sub_completion n next_uvar s1 ((t1,t2)::ts) s3`,
  rw [sub_completion_def, pure_add_constraints_def]);
val _ = show "sub_completion_unify2_typed" sub_completion_unify2_replay;

val sub_completion_infer_replay = Q.prove(
  `!l ienv e st1 t st2 n ts2 s.
    infer_e l ienv e st1 = (M_success t, st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    ⇒
    ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s`,
  rw [sub_completion_def, pure_add_constraints_append] >>
  imp_res_tac infer_e_constraints >>
  imp_res_tac infer_e_next_uvar_mono >>
  qexists_tac `ts` >>
  rw [] >|
  [qexists_tac `st2.subst` >>
       rw [],
   full_simp_tac (srw_ss()++ARITH_ss) [SUBSET_DEF]]);
val _ = show "sub_completion_infer_typed" sub_completion_infer_replay;

val sub_completion_add_constraints_replay = Q.prove(
  `!s1 ts1 s2 n next_uvar s3 ts2.
    pure_add_constraints s1 ts1 s2 ∧
    sub_completion n next_uvar s2 ts2 s3
    ⇒
    sub_completion n next_uvar s1 (ts1++ts2) s3`,
  induct_on `ts1` >>
  rw [pure_add_constraints_def] >>
  Cases_on `h` >>
  fs [pure_add_constraints_def] >>
  res_tac >>
  fs [sub_completion_def] >>
  rw [] >>
  fs [pure_add_constraints_def, pure_add_constraints_append] >>
  metis_tac []);
val _ = show "sub_completion_add_constraints_typed" sub_completion_add_constraints_replay;

val sub_completion_more_vars_replay = Q.prove(
  `!m n1 n2 s1 ts s2.
    sub_completion m (n1 + n2) s1 ts s2 ⇒ sub_completion m n1 s1 ts s2`,
  rw [sub_completion_def] >>
  rw [] >>
  full_simp_tac (srw_ss()++ARITH_ss) [SUBSET_DEF]);
val _ = show "sub_completion_more_vars_typed" sub_completion_more_vars_replay;
