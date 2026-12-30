(* Typed source-statement captures for type_eDetermScript.sml. *)
load "inferPropsTheory";
load "namespacePropsTheory";
load "primTypesTheory";
load "typeSysPropsTheory";
load "semanticPrimitivesTheory";
load "semanticPrimitivesPropsTheory";
load "ml_monadBaseTheory";
load "preamble";
load "infer_eSoundTheory";
load "envRelTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferTheory inferPropsTheory unifyTheory envRelTheory
  typeSystemTheory primTypesTheory semanticPrimitivesTheory
  typeSysPropsTheory namespacePropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_type_eDeterm_probe";

val _ = print "infer_pe_complete_typed=";
val _ = print_term (Parse.Term `
  ienv_ok {} ienv ∧
  env_rel_complete FEMPTY ienv tenv (bind_tvar tvs Empty) ∧
  ALL_DISTINCT (pat_bindings p) ∧
  type_p tvs tenv p t1 tenv1 ∧
  type_e tenv (bind_tvar tvs Empty) e t1
  ⇒
  ?t t' new_bindings st st' s constrs s'.
    infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
    infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
    t_unify st'.subst t t' = SOME s ∧
    sub_completion tvs st'.next_uvar s constrs s' ∧
    FDOM s' = count st'.next_uvar ∧
    t1 = convert_t (t_walkstar s' t') ∧
    t1 = convert_t (t_walkstar s' t) ∧
    t_wfs s ∧
    EVERY (λ(n,t). check_t tvs {} (t_walkstar s' t)) new_bindings ∧
    convert_env s' new_bindings = tenv1`);
val _ = print "\n";

val _ = print "unconvert_11_typed=";
val _ = print_term (Parse.Term `
  !t1 t2. check_freevars 0 [] t1 ∧ check_freevars 0 [] t2 ⇒
  (unconvert_t t1 = unconvert_t t2 ⇔ t1 = t2)`);
val _ = print "\n";

val _ = print "infer_e_type_pe_determ_typed=";
val _ = print_term (Parse.Term `
  !loc ienv p e st st' t t' tenv' s.
  ALL_DISTINCT (MAP FST tenv') ∧
  ienv_ok {} ienv ∧
  env_rel_complete FEMPTY ienv tenv Empty ∧
  infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
  infer_p loc ienv p st = (M_success (t', tenv'), st') ∧
  t_unify st'.subst t t' = SOME s ∧
  EVERY (\(n, t). check_t 0 {} (t_walkstar s t)) tenv'
  ⇒
  type_pe_determ tenv Empty p e`);
val _ = print "\n";

val _ = print "env_rel_sound_weaken_typed=";
val env_rel_sound_weaken_term = Parse.Term `
  env_rel_sound FEMPTY ienv tenv tenvE ∧ t_wfs s ⇒
   env_rel_sound s ienv tenv tenvE`;
val env_rel_sound_weaken_gen =
  GEN_ALL (mk_oracle_thm "probe" ([], env_rel_sound_weaken_term));
val _ = print_term (concl env_rel_sound_weaken_gen);
val _ = print "\n";

val _ = print "type_pe_determ_infer_e_typed=";
val _ = print_term (Parse.Term `
  !loc ienv p e st st' t t' new_bindings s.
  ALL_DISTINCT (MAP FST new_bindings) ∧
  env_rel_sound FEMPTY ienv tenv Empty ∧
  ienv_ok {} ienv ∧
  infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
  infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
  t_unify st'.subst t t' = SOME s ∧
  type_pe_determ tenv Empty p e
  ⇒
  EVERY (\(n, t). check_t 0 {} (t_walkstar s t)) new_bindings`);
val _ = print "\n";

val _ = print "infer_funs_complete_typed=";
val _ = print_term (Parse.Term `
  ienv_ok {} ienv ∧
  tenv_ok tenv ∧
  env_rel_complete FEMPTY ienv tenv Empty ∧
  type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs Empty)) funs bindings
  ⇒
  ∃funs_ts st st' constr s.
  infer_funs loc
    (ienv with inf_v:= nsAppend (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar)) funs (MAP (λn. Infer_Tuvar n)
       (COUNT_LIST (LENGTH funs))))) ienv.inf_v) funs ((init_infer_state ss) with next_uvar:= (init_infer_state ss).next_uvar + LENGTH funs) =
    (M_success funs_ts,st) ∧
  st.next_uvar = st'.next_uvar ∧
  st.next_id = st'.next_id ∧
  pure_add_constraints st.subst
    (ZIP (MAP (λn. Infer_Tuvar ((init_infer_state ss).next_uvar + n))
              (COUNT_LIST (LENGTH funs)),funs_ts)) st'.subst ∧
  check_s 0 (count st'.next_uvar) st'.subst ∧
  sub_completion tvs st'.next_uvar st'.subst constr s ∧
  FDOM s = count st'.next_uvar ∧
  MAP SND bindings = MAP (convert_t o t_walkstar s) funs_ts`);
val _ = print "\n";
