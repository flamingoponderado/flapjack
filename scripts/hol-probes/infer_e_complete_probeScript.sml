(* Typed statement captures for the first pure-constraint lemmas of
   infer_eCompleteScript.sml.  The theories defining the statement are loaded;
   the script statements are parsed with source types. *)
load "preamble";
load "infer_eSoundTheory";
load "envRelTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferTheory inferPropsTheory unifyTheory envRelTheory typeSystemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_infer_e_complete_probe";

val _ = print "pure_add_constraints_success_typed=";
val _ = print_term (Parse.Term `
  !s constraints s'.
  t_wfs s ∧
  pure_add_constraints s constraints s'
  ⇒
  s SUBMAP s' ∧
  FDOM s ⊆ FDOM s' ∧
  t_compat s s' ∧
  t_wfs s'`);
val _ = print "\n";

val _ = print "t_compat_pure_add_constraints_1_typed=";
val _ = print_term (Parse.Term `
  !ls s sx.
  t_compat s sx ∧ EVERY (\x,y. t_walkstar sx x = t_walkstar sx y) ls
  ⇒
  ?si. pure_add_constraints s ls si ∧ t_compat si sx`);
val _ = print "\n";

val _ = print "t_compat_pure_add_constraints_2_typed=";
val _ = print_term (Parse.Term `
  !ls s sx.
  t_wfs s ∧
  pure_add_constraints s ls sx
  ⇒
  EVERY (\x,y. t_walkstar sx x = t_walkstar sx y) ls`);
val _ = print "\n";

val _ = print "pure_add_constraints_functional_typed=";
val _ = print_term (Parse.Term `
  !constraints s s' s''.
  t_wfs s ∧
  pure_add_constraints s constraints s' ∧
  pure_add_constraints s constraints s'' ⇒ s' = s''`);
val _ = print "\n";

val _ = print "pure_add_constraints_swap_lemma_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ∧
  pure_add_constraints s (a++b) sx
  ⇒
  ?si. pure_add_constraints s (b++a) si ∧
       t_compat si sx`);
val _ = print "\n";

val _ = print "pure_add_constraints_swap_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ∧
  pure_add_constraints s (a++b) sx
  ⇒
  ?si. pure_add_constraints s (b++a) si ∧
       t_compat si sx ∧
       t_compat sx si`);
val _ = print "\n";

val _ = print "extend_t_vR_WF_typed=";
val _ = print_term (Parse.Term `
  (check_t lim {} n ∧
   WF (t_vR s)) ⇒
   WF (t_vR (s |+ (uvar,n)))`);
val _ = print "\n";

val _ = print "not_t_oc_typed=";
val _ = print_term (Parse.Term `
  (!t s v lim. t_wfs s ∧ check_t lim {} t ⇒ ¬ t_oc s t v) ∧
  (!ts s t v lim. t_wfs s ∧ EVERY (check_t lim {}) ts ⇒
    ~ EXISTS (\t. t_oc s t v) ts)`);
val _ = print "\n";

val _ = print "FDOM_extend_typed=";
val _ = print_term (Parse.Term `
  FDOM s = count next_uvar ⇒
   FDOM (s |+ (next_uvar, n)) = count (SUC next_uvar)`);
val _ = print "\n";

val _ = print "pure_add_constraints_exists_typed=";
val _ = print_term (Parse.Term `
  !s ts next_uvar lim.
  t_wfs s ∧
  FDOM s = count next_uvar ∧
  EVERY (check_freevars lim []) ts
  ⇒
  let tys = MAP ( λn. (next_uvar+n)) (COUNT_LIST (LENGTH ts)) in
  let targs = MAP unconvert_t ts in
  let constraints = ZIP ((MAP Infer_Tuvar tys),targs) in
  let extension = ZIP (tys,targs) in
  pure_add_constraints s constraints (s|++extension)`);
val _ = print "\n";

val _ = print "check_t_t_walkstar_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ⇒
  !tvs (uvars:num ->bool) t. check_t tvs {} (t_walkstar s t) ⇒ check_t tvs (FDOM s) t`);
val _ = print "\n";

val _ = print "t_walkstar_ignore_inc_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ⇒
  (!t.(!uv. uv ∈ FDOM s ⇒ check_t 0 {} (t_walkstar s (Infer_Tuvar uv)))
  ⇒
  t_walkstar (infer_deBruijn_inc tvs o_f s) t = t_walkstar s t) ∧
  (!ts. (!t.(!uv. uv ∈ FDOM s ⇒ check_t 0 {} (t_walkstar s (Infer_Tuvar uv)))
  ⇒
  EVERY (\t. t_walkstar (infer_deBruijn_inc tvs o_f s) t = t_walkstar s t) ts))`);
val _ = print "\n";

val _ = print "SUBMAP_FUPDATE_LIST_NON_EXIST_typed=";
val _ = print_term (Parse.Term `
  set (MAP FST ls) ∩ (FDOM s) = {} ⇒ s SUBMAP (s|++ls)`);
val _ = print "\n";

val _ = print "t_vwalk_o_f_id_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ⇒
  !t. t_vwalk (infer_deBruijn_inc 0 o_f s) t = t_vwalk s t`);
val _ = print "\n";

val _ = print "t_walkstar_o_f_id_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ⇒
  !t. t_walkstar ((infer_deBruijn_inc 0) o_f s) t = t_walkstar s t`);
val _ = print "\n";

val _ = print "deBruijn_subst_id_typed=";
val _ = print_term (Parse.Term `
  (!t. deBruijn_subst 0 [] t = t) ∧
  (!ts. MAP (deBruijn_subst 0 []) ts = ts)`);
val _ = print "\n";

val _ = print "tscheme_approx_weakening2_typed=";
val _ = print_term (Parse.Term `
  tscheme_approx tvs s t1 t2 ∧
  t_compat s s' ∧
  FDOM s ⊆ FDOM s' ⇒
  tscheme_approx tvs s' t1 t2`);
val _ = print "\n";

val _ = print "env_rel_complete_t_compat_typed=";
val _ = print_term (Parse.Term `
  t_compat s s' ∧
  FDOM s ⊆ FDOM s' ∧
  t_wfs s' ∧
  env_rel_complete s ienv tenv tenvE ⇒
  env_rel_complete s' ienv tenv tenvE`);
val _ = print "\n";

val _ = print "NOT_SOME_NONE_typed=";
val _ = print_term (Parse.Term `
  (!x. A ≠ SOME x) ⇒ A = NONE`);
val _ = print "\n";

val _ = print "t_walk_submap_walkstar_typed=";
val _ = print_term (Parse.Term `
  !s s'. s SUBMAP s' ∧ t_wfs s ∧ t_wfs s'
  ⇒
  (!h. t_walk s (t_walkstar s' h) = t_walkstar s' h) ∧
  (!hs. MAP ((t_walk s) o t_walkstar s') hs = MAP (t_walkstar s') hs)`);
val _ = print "\n";

val _ = print "t_unify_to_pure_add_constraints_typed=";
val _ = print_term (Parse.Term `
  !s s' h t constraints s''.
  pure_add_constraints s (constraints ++ [h,t]) s'' ⇒
  (?s'. pure_add_constraints s constraints s' ∧
  t_unify s' h t = SOME s'')`);
val _ = print "\n";

val _ = print "add_constraint_success2_typed=";
val _ = print_term (Parse.Term `
  !l t1 t2 st st' x.
  add_constraint l t1 t2 st = (M_success x, st') ⇔
  x = () ∧
  pure_add_constraints st.subst [t1,t2] st'.subst ∧
  st'.next_uvar = st.next_uvar ∧
  st'.next_id = st.next_id`);
val _ = print "\n";

val _ = print "pure_add_constraints_combine_typed=";
val _ = print_term (Parse.Term `
  (?st'. (pure_add_constraints st.subst ls st'.subst ∧ st'.next_uvar = x1 ∧ st'.next_id = x2) ∧
  (pure_add_constraints st'.subst ls' st''.subst ∧ y1 = st'.next_uvar ∧ y2 = st'.next_id))
  ⇔
  pure_add_constraints st.subst (ls++ls') st''.subst ∧ y1 = x1 ∧ y2 = x2`);
val _ = print "\n";

val _ = print "t_unify_ignore_typed=";
val _ = print_term (Parse.Term `
  (!s t t'.
  t_wfs s ⇒
  t_walkstar s t = t_walkstar s t' ⇒
  t_unify s t t' = SOME s) ∧
  (!s ts ts'.
  t_wfs s ⇒
  MAP (t_walkstar s) ts = MAP (t_walkstar s) ts' ⇒
  ts_unify s ts ts' = SOME s)`);
val _ = print "\n";

val _ = print "pure_add_constraints_ignore_typed=";
val _ = print_term (Parse.Term `
  !s ls. t_wfs s ∧ EVERY (λx,y. t_walkstar s x = t_walkstar s y) ls
  ⇒ pure_add_constraints s ls s`);
val _ = print "\n";

val _ = print "t_compat_ground_typed=";
val _ = print_term (Parse.Term `
  t_compat a b
  ⇒
  ∀uv. uv ∈ FDOM a ∧
       check_t tvs {} (t_walkstar a (Infer_Tuvar uv))
       ⇒ uv ∈ FDOM b ∧
         check_t tvs {} (t_walkstar b (Infer_Tuvar uv))`);
val _ = print "\n";

val _ = print "t_walkstar_tuvar_props2_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ∧ t_walkstar s x = Infer_Tuvar uv
  ⇒
  ?k. x = Infer_Tuvar k ∧
      (k = uv ⇒ k ∉ FDOM s) ∧
      (k ≠ uv ⇒ k ∈ FDOM s)`);
val _ = print "\n";

val _ = print "check_t_less_typed=";
val _ = print_term (Parse.Term `
  (!t.
  t_wfs s ∧
  (!uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  check_t 0 uvars t
  ⇒
  check_t n (uvars ∩ (COMPL (FDOM s))) (t_walkstar s t)) ∧
  (!ts.
  t_wfs s ∧
  (!uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  EVERY (check_t 0 uvars) ts
  ⇒
  EVERY (check_t n (uvars ∩ (COMPL (FDOM s)))) (MAP (t_walkstar s) ts))`);
val _ = print "\n";

val _ = print "t_compat_bi_ground_typed=";
val _ = print_term (Parse.Term `
  (!uv. uv ∈ FDOM a ⇒ check_t n {} (t_walkstar a (Infer_Tuvar uv))) ∧
  t_compat a b ∧
  t_compat b a
  ⇒
  (!uv. uv ∈ FDOM b ⇒ check_t n {} (t_walkstar b (Infer_Tuvar uv))) ∧
  FDOM a = FDOM b ∧
  ((!t. t_walkstar a t = t_walkstar b t) ∧
  (!ts. MAP (t_walkstar a) ts = MAP (t_walkstar b) ts))`);
val _ = print "\n";

val _ = print "extend_one_props_typed=";
val _ = print_term (Parse.Term `
  t_wfs st.subst ∧
  t_wfs s ∧
  pure_add_constraints st.subst constraints s ∧
  (∀uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  check_freevars n [] t ∧
  FDOM s = count st.next_uvar ⇒
  let s' = s|++[(st.next_uvar,unconvert_t t)] in
  t_wfs s' ∧
  pure_add_constraints s [Infer_Tuvar st.next_uvar,unconvert_t t] s' ∧
  s SUBMAP s' ∧
  st.subst SUBMAP s' ∧
  pure_add_constraints st.subst
    (constraints ++ [(Infer_Tuvar st.next_uvar,unconvert_t t)]) s' ∧
  FDOM s' = count (st.next_uvar +1) ∧
  t_walkstar s' (Infer_Tuvar st.next_uvar) = unconvert_t t ∧
  ∀uv. uv ∈ FDOM s' ⇒ check_t n {} (t_walkstar s' (Infer_Tuvar uv))`);
val _ = print "\n";

val _ = print "submap_t_walkstar_replace_typed=";
val _ = print_term (Parse.Term `
  t_wfs s' ∧
  s SUBMAP s' ∧
  check_t n {} (t_walkstar s h)
  ⇒
  t_walkstar s h = t_walkstar s' h`);
val _ = print "\n";

val _ = print "extend_multi_props_typed=";
val _ = print_term (Parse.Term `
  !st constraints s ts n.
  t_wfs st.subst ∧
  t_wfs s ∧
  pure_add_constraints st.subst constraints s ∧
  (∀uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  EVERY (check_freevars n []) ts ∧
  FDOM s = count st.next_uvar ⇒
  let tys = MAP ( λn. (st.next_uvar+n)) (COUNT_LIST (LENGTH ts)) in
  let targs = MAP unconvert_t ts in
  let new_constraints = ZIP ((MAP Infer_Tuvar tys),targs) in
  let extension = ZIP (tys,targs) in
  let s' = s|++extension in
  pure_add_constraints s new_constraints s' ∧
  pure_add_constraints st.subst (constraints++new_constraints) s' ∧
  t_wfs s' ∧
  s SUBMAP s' ∧
  st.subst SUBMAP s' ∧
  FDOM s' = count (st.next_uvar +LENGTH ts) ∧
  (∀n. n<LENGTH ts ⇒
  t_walkstar s' (Infer_Tuvar (st.next_uvar+n)) = EL n targs) ∧
  ∀uv. uv ∈ FDOM s' ⇒ check_t n {} (t_walkstar s' (Infer_Tuvar uv))`);
val _ = print "\n";

val _ = print "constrain_op_complete_simple_helper_typed=";
val _ = print_term (Parse.Term `
  !n.
    sub_completion n st.next_uvar st.subst constraints s ∧
    type_op op ts t ∧
    MAP (convert_t o (t_walkstar s)) ts' = ts ∧
    FST (op_simple_constraints op) ∧
    FDOM st.subst ⊆ count st.next_uvar ∧
    FDOM s = count st.next_uvar ∧
    t_wfs st.subst ∧
    EVERY (check_t n {}) (MAP (t_walkstar s) ts') ∧
    check_freevars n [] t
    ⇒
    ?st' xs t'.
    t = convert_t (t_walkstar s t') ∧
    pure_add_constraints s xs s ∧
    (!l st'.
      st'.next_uvar = st.next_uvar ∧
      st'.next_id = st.next_id ∧
      pure_add_constraints st.subst xs st'.subst ==>
      constrain_op l op ts' st = (M_success t',st'))`);
val _ = print "\n";

val _ = print "constrain_op_complete_typed=";
val _ = print_term (Parse.Term `
  !n.
type_op op ts t ∧
sub_completion n st.next_uvar st.subst constraints s ∧
FDOM st.subst ⊆ count st.next_uvar ∧
FDOM s = count st.next_uvar ∧
t_wfs st.subst ∧
MAP (convert_t o (t_walkstar s)) ts' = ts ∧
EVERY (check_t n {}) (MAP (t_walkstar s) ts') ∧
check_freevars n [] t
⇒
?t' st' s' constraints'.
constrain_op l op ts' st = (M_success t',st') ∧
sub_completion n st'.next_uvar st'.subst constraints' s' ∧
t_compat s s' ∧
FDOM st'.subst ⊆ count st'.next_uvar ∧
FDOM s' = count st'.next_uvar ∧
t = convert_t (t_walkstar s' t')`);
val _ = print "\n";

val simp_tenv_invC_def = Define `
  simp_tenv_invC s tvs tenv tenvE ⇔
  (!n t. ALOOKUP tenvE n = SOME t
  ⇒
  check_freevars tvs [] t ∧
  ?t'. ALOOKUP tenv n = SOME t' ∧
       unconvert_t t = t_walkstar s t') ∧
  !n t'. ALOOKUP tenv n = SOME t' ⇒
  ?t. ALOOKUP tenvE n = SOME t`;

val _ = print "simp_tenv_invC_def_typed=";
val _ = print_term (Parse.Term `
  simp_tenv_invC s tvs tenv tenvE ⇔
  (!n t. ALOOKUP tenvE n = SOME t
  ⇒
  check_freevars tvs [] t ∧
  ?t'. ALOOKUP tenv n = SOME t' ∧
       unconvert_t t = t_walkstar s t') ∧
  !n t'. ALOOKUP tenv n = SOME t' ⇒
  ?t. ALOOKUP tenvE n = SOME t`);
val _ = print "\n";

val _ = print "simp_tenv_invC_empty_typed=";
val _ = print_term (Parse.Term `
  simp_tenv_invC s n [] []`);
val _ = print "\n";

val _ = print "simp_tenv_invC_more_typed=";
val _ = print_term (Parse.Term `
  simp_tenv_invC s tvs tenv tenvE ∧
  t_compat s s' ⇒
  simp_tenv_invC s' tvs tenv tenvE`);
val _ = print "\n";

val _ = print "simp_tenv_invC_append_typed=";
val _ = print_term (Parse.Term `
  simp_tenv_invC s'' tvs tenv tenvE ∧
  simp_tenv_invC s'' tvs tenv' tenvE'
  ⇒
  simp_tenv_invC s'' tvs (tenv'++tenv) (tenvE' ++ tenvE)`);
val _ = print "\n";

val _ = print "infer_p_complete_typed=";
val _ = print_term (Parse.Term `
  (!tvs tenv p t tenvE.
  type_p tvs tenv p t tenvE
  ⇒
  !l s ienv st constraints.
  tenv_ctor_ok tenv.c ∧
  ienv.inf_c = tenv.c ∧
  ienv.inf_t = tenv.t ∧
  tenv_abbrev_ok tenv.t ∧
  t_wfs st.subst ∧
  sub_completion tvs st.next_uvar st.subst constraints s ∧
  FDOM st.subst ⊆ count st.next_uvar ∧
  FDOM s = count st.next_uvar
  ⇒
  ?t' new_bindings st' s' constraints'.
    infer_p l ienv p st  = (M_success (t',new_bindings),st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    FDOM st'.subst ⊆ count st'.next_uvar ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    simp_tenv_invC s' tvs new_bindings tenvE ∧
    t = convert_t (t_walkstar s' t')) ∧
  (!tvs tenv ps ts tenvE.
  type_ps tvs tenv ps ts tenvE
  ⇒
  !l s ienv st constraints.
  tenv_ctor_ok tenv.c ∧
  ienv.inf_c = tenv.c ∧
  ienv.inf_t = tenv.t ∧
  tenv_abbrev_ok tenv.t ∧
  t_wfs st.subst ∧
  sub_completion tvs st.next_uvar st.subst constraints s ∧
  FDOM st.subst ⊆ count st.next_uvar ∧
  FDOM s = count st.next_uvar
  ⇒
  ?ts' new_bindings st' s' constraints'.
    infer_ps l ienv ps st = (M_success (ts',new_bindings),st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    FDOM st'.subst ⊆ count st'.next_uvar ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    simp_tenv_invC s' tvs new_bindings tenvE ∧
    ts = MAP (convert_t o t_walkstar s') ts')`);
val _ = print "\n";

val _ = print "sub_completion_completes_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ∧
  check_t 0 (count n) t ∧
  FDOM s = count n ∧
  (!uv. uv < n ⇒
    check_t tvs {} (t_walkstar s (Infer_Tuvar uv)))
  ⇒
  check_t tvs {} (t_walkstar s t)`);
val _ = print "\n";

val _ = print "lookup_var_bind_var_list_typed=";
val _ = print_term (Parse.Term `
  !bindings.
  lookup_var x (bind_var_list 0 bindings tenvE) tenv =
  case x of
  Short id =>
    (case ALOOKUP bindings id of
      SOME t => SOME (0,t)
    | NONE => lookup_var x tenvE tenv)
  | _ => lookup_var x tenvE tenv`);
val _ = print "\n";

val _ = print "deBrujin_subst_excess_typed=";
val _ = print_term (Parse.Term `
  (∀n targs t t'.
  check_freevars (LENGTH targs) [] t ∧
  deBruijn_subst n targs t = t'
  ⇒
  ∀ls.
  deBruijn_subst n (targs++ls) t = t')`);
val _ = print "\n";

val _ = print "convert_infer_deBruijn_subst_typed=";
val _ = print_term (Parse.Term `
  ∀subst t.
  check_t (LENGTH subst) {} t ⇒
  convert_t (infer_deBruijn_subst subst t) =
  deBruijn_subst 0 (MAP convert_t subst) (convert_t t)`);
val _ = print "\n";

val _ = print "t_walkstar_infer_db_subst_typed=";
val _ = print_term (Parse.Term `
  ∀s s' uvars subst tvs.
  s SUBMAP s' ∧ t_wfs s' ∧
  FDOM s = count uvars ∧
  (∀n. n < uvars ⇒ check_t tvs {} (t_walkstar s (Infer_Tuvar n))) ∧
  (∀n. n < LENGTH subst ⇒ t_walkstar s' (Infer_Tuvar (n + uvars)) = t_walkstar s (EL n subst))
  ⇒
  (∀t.
  check_t (LENGTH subst) (count uvars) t ⇒
  t_walkstar s (infer_deBruijn_subst subst t) =
  t_walkstar s' (infer_deBruijn_subst (MAP (λn. Infer_Tuvar (n + uvars)) (COUNT_LIST (LENGTH subst))) t)) ∧
  ∀ts.
  EVERY (check_t (LENGTH subst) (count uvars)) ts ⇒
  MAP (t_walkstar s o infer_deBruijn_subst subst) ts =
  MAP (t_walkstar s' o infer_deBruijn_subst (MAP (λn. Infer_Tuvar (n + uvars)) (COUNT_LIST (LENGTH subst)))) ts`);
val _ = print "\n";

val _ = print "ienv_val_ok_more_typed=";
val _ = print_term (Parse.Term `
  (ienv_val_ok cuvs env ∧ cuvs ⊆ cuvs' ⇒
  ienv_val_ok cuvs' env) ∧
  (ienv_val_ok (count uvs) env ∧ uvs ≤ uvs' ⇒
  ienv_val_ok (count uvs') env)`);
val _ = print "\n";

val _ = print "infer_pes_complete_typed=";
val _ = print_term (Parse.Term `
  ∀pes st' constraints' s'.
  pes ≠ [] ∧
  ienv_ok (count uvar) ienv ∧
  uvar ≤ st'.next_uvar ∧
  t_wfs st'.subst ∧
  env_rel_complete s' ienv tenv tenvE ∧
  (∀x::set pes.
    ∃bindings.
      ALL_DISTINCT (pat_bindings (FST x)) ∧
      type_p (num_tvs tenvE) tenv (FST x) t1 bindings ∧
      type_e tenv (bind_var_list 0 bindings tenvE) (SND x) t2 ∧
      ∀l s'' ienv' st'' constraints''.
        ienv_ok (count st''.next_uvar) ienv' ∧ t_wfs st''.subst ∧
        FDOM st''.subst ⊆ count st''.next_uvar ∧
        sub_completion (num_tvs (bind_var_list 0 bindings tenvE)) st''.next_uvar st''.subst constraints'' s'' ∧
        FDOM s'' = count st''.next_uvar ∧
        env_rel_complete s'' ienv' tenv (bind_var_list 0 bindings tenvE) ⇒
        ∃t'' st''' s''' constraints'''.
          infer_e l ienv' (SND x) st'' = (M_success t'',st''') ∧
          sub_completion (num_tvs tenvE) st'''.next_uvar st'''.subst constraints''' s''' ∧
          FDOM st'''.subst ⊆ count st'''.next_uvar ∧
          FDOM s''' = count st'''.next_uvar ∧ t_compat s'' s''' ∧
          t2 = convert_t (t_walkstar s''' t'')) ∧
  sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
  FDOM st'.subst ⊆ count st'.next_uvar ∧
  FDOM s' = count st'.next_uvar ∧
  unconvert_t t1 = t_walkstar s' t1' ∧
  unconvert_t t2 = t_walkstar s' t2'
  ⇒
  ?st'' s'' constraints''.
  infer_pes l ienv pes t1' t2' st' = (M_success (), st'') ∧
  sub_completion (num_tvs tenvE) st''.next_uvar st''.subst constraints'' s'' ∧
  FDOM st''.subst ⊆ count st''.next_uvar ∧
  FDOM s'' = count st''.next_uvar ∧
  t_compat s' s''`);
val _ = print "\n";

val _ = print "infer_e_complete_typed=";
val _ = print_term (Parse.Term `
  (!tenv tenvE e t.
   type_e tenv tenvE e t
   ⇒
   !loc s ienv st constraints.
     ienv_ok (count st.next_uvar) ienv ∧
     t_wfs st.subst ∧
     FDOM st.subst ⊆ count st.next_uvar ∧
     sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
     FDOM s = count st.next_uvar ∧
     env_rel_complete s ienv tenv tenvE
     ⇒
     ?t' st' s' constraints'.
       infer_e loc ienv e st = (M_success t', st') ∧
       sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
       FDOM st'.subst ⊆  count st'.next_uvar ∧
       FDOM s' = count st'.next_uvar ∧
       t_compat s s' ∧
       t = convert_t (t_walkstar s' t')) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts
   ⇒
   !loc s ienv st constraints.
     ienv_ok (count st.next_uvar) ienv ∧
     t_wfs st.subst ∧
     FDOM st.subst ⊆ count st.next_uvar ∧
     sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
     FDOM s = count st.next_uvar ∧
     env_rel_complete s ienv tenv tenvE
     ⇒
     ?ts' st' s' constraints'.
       infer_es loc ienv es st = (M_success ts', st') ∧
       sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
       FDOM st'.subst ⊆ count st'.next_uvar ∧
       FDOM s' = count st'.next_uvar ∧
       t_compat s s' ∧
       ts = MAP (convert_t o t_walkstar s') ts') ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env
   ⇒
   !loc s ienv st constraints.
     ienv_ok (count st.next_uvar) ienv ∧
     t_wfs st.subst ∧
     FDOM st.subst ⊆ count st.next_uvar ∧
     sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
     FDOM s = count st.next_uvar ∧
     env_rel_complete s ienv tenv tenvE
     ⇒
     ?env' st' s' constraints'.
       infer_funs loc ienv funs st = (M_success env', st') ∧
       sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
       FDOM st'.subst ⊆ count st'.next_uvar ∧
       FDOM s' = count st'.next_uvar ∧
       t_compat s s' ∧
       MAP SND env = MAP (convert_t o t_walkstar s') env')`);
val _ = print "\n";
