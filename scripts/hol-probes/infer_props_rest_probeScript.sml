(* Typed source-statement captures for the remaining inferPropsScript.sml
   declarations. Exported theorems are read from the theory database; local
   statements are parsed from their exact source shapes with show_types on. *)
load "preamble";
load "inferPropsTheory";
load "typeSysPropsTheory";
load "semanticPrimitivesTheory";
load "inferTheory";
load "unifyTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferPropsTheory inferTheory unifyTheory typeSystemTheory
  semanticPrimitivesTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_infer_props_rest_probe";

val op_case_term = Parse.Term `
  (!l op ts st.
    constrain_op l op ts st = (case op of
        Opapp => let x = () in constrain_op l op ts st
      | _ => constrain_op l op ts st))`;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

fun capture (label : string) (name : string) (t : term) =
  (print (label ^ "="); print_term t; print "\n");

val _ = show "check_dup_ctors_thm_typed" inferPropsTheory.check_dup_ctors_thm;
val _ = show "constrain_op_wfs_typed" inferPropsTheory.constrain_op_wfs;
val _ = show "infer_d_wfs_typed" inferPropsTheory.infer_d_wfs;

val _ = capture "add_constraints_nil2_success_typed" "add_constraints_nil2_success"
  (Parse.Term `
  (!l ts1 st st' x.
    (add_constraints l ts1 [] st = ((M_success x :(unit, locs option # mlstring) exc), st')) =
      (ts1 = [] /\ st = st'))`);

val _ = capture "add_constraints_cons2_success_typed" "add_constraints_cons2_success"
  (Parse.Term `
  (!l ts1 t2 ts2 st st' x.
    (add_constraints l ts1 (t2 :: ts2) st =
        ((M_success x :(unit, locs option # mlstring) exc), st')) =
      (?t1 tl1 st''. ts1 = t1 :: tl1 /\
        add_constraint l t1 t2 st = ((M_success () :(unit, locs option # mlstring) exc), st'') /\
        add_constraints l tl1 ts2 st'' = ((M_success x :(unit, locs option # mlstring) exc), st')))`);

val _ = capture "constrain_op_op_case_typed" "constrain_op_op_case" op_case_term;

val _ = capture "fst_lem_typed" "fst_lem"
  (Parse.Term `
  FST = (\(x,y).x)`);

val _ = capture "pure_add_constraints_append2_typed" "pure_add_constraints_append2"
  (Parse.Term `
  (!s1 ts s2 t1 t2.
    t_wfs s1 /\
    pure_add_constraints s1 ts s2 /\
    (t_walkstar s1 t1 = t_walkstar s1 t2)
    ⇒
    (t_walkstar s2 t1 = t_walkstar s2 t2))`);

val _ = capture "t_walkstar_check_prime_typed" "t_walkstar_check'"
  (Parse.Term `
  (!s. t_wfs s ⇒
    !t tvs uvs.
      check_s tvs (uvs ∪ FDOM s) s /\
      check_t tvs (uvs ∪ FDOM s) t
      ⇒
      check_t tvs uvs (t_walkstar s t))`);

val _ = capture "t_walkstar_uncheck_lem_typed" "t_walkstar_uncheck_lem"
  (Parse.Term `
  (!s. t_wfs s ⇒
    ∀t max_tvs uvs.
    check_t max_tvs uvs (t_walkstar s t) ⇒
    check_t max_tvs (uvs ∪ FDOM s) t)`);

val _ = capture "generalise_complete_lemma_typed" "generalise_complete_lemma"
  (Parse.Term `
  (!tvs ts.
    (∀uv. uv ∈ FDOM (FEMPTY |++ ts) ⇒ ∃tv. (FEMPTY |++ ts) ' uv = tv ∧ tv < tvs)
    ⇒
    (∀uv. uv ∈ FDOM (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) ts)
      ⇒ ∃tv. (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) ts) ' uv =
          Infer_Tvar_db tv ∧ tv < tvs))`);

val _ = capture "generalise_complete_lemma2_typed" "generalise_complete_lemma2"
  (Parse.Term `
  (!s ts.
    t_wfs s /\
    ALL_DISTINCT (MAP FST ts) /\
    EVERY (\t. t = Infer_Tapp [] TC_unit ∨ ?tvs. t = Infer_Tvar_db tvs) (MAP SND ts) /\
    DISJOINT (FDOM s) (FDOM (FEMPTY |++ ts))
    ⇒
    pure_add_constraints s (MAP (\(uv,t). (Infer_Tuvar uv, t)) ts) (s |++ ts))`);

val _ = capture "generalise_complete_lemma4_typed" "generalise_complete_lemma4"
  (Parse.Term `
  (!s. t_wfs s ⇒
    !t s'. t_wfs (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') ∧
           ALL_DISTINCT (MAP FST s') ∧
           DISJOINT (FDOM s) (FDOM (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s'))
           ⇒
           infer_subst_var (FEMPTY |++ s') (t_vwalk s t) =
             t_vwalk (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') t)`);

val _ = capture "generalise_complete_lemma5_typed" "generalise_complete_lemma5"
  (Parse.Term `
  (!s. t_wfs s ⇒
    !t s'. t_wfs (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') ⇒
           ALL_DISTINCT (MAP FST s') ∧
           DISJOINT (FDOM s) (FDOM (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s'))
           ⇒
           infer_subst (FEMPTY |++ s') (t_walkstar s t) =
             t_walkstar (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') t)`);

val _ = capture "t_unify_check_s_help_typed" "t_unify_check_s_help"
  (Parse.Term `
  (!s t1 t2. t_wfs s ⇒
    !tvs uvs s'. check_s tvs uvs s ∧
           check_t tvs uvs t1 ∧
           check_t tvs uvs t2 ∧
           (t_unify s t1 t2 = SOME s')
           ⇒
           check_s tvs uvs s') ∧
 (!s ts1 ts2. t_wfs s ⇒
    !tvs uvs s'. check_s tvs uvs s ∧
           EVERY (check_t tvs uvs) ts1 ∧
           EVERY (check_t tvs uvs) ts2 ∧
           (ts_unify s ts1 ts2 = SOME s')
           ⇒
           check_s tvs uvs s')`);
