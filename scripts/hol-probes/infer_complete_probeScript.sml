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

Inductive type_d_canon:
(!n tvs tenv p e t bindings locs.
  (is_value e /\
  ALL_DISTINCT (pat_bindings p) /\
  type_p tvs tenv p t bindings /\
  type_e tenv (bind_tvar tvs Empty) e t /\
  (! tvs' bindings' t'.
  (type_p tvs' tenv p t' bindings' /\
  type_e tenv (bind_tvar tvs' Empty) e t' ∧
  EVERY (λ(k,t).  set_tids_subset (count n) t) bindings'
  ) ==>
        EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings))))
  ==>
  type_d_canon n tenv (Dlet locs p e)
    0
    <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>) ∧
(!n tenv p e t bindings locs.
  ((~ (is_value e) /\ type_pe_determ_canon n tenv Empty p e) /\
  ALL_DISTINCT (pat_bindings p) /\
  type_p(( 0 : num)) tenv p t bindings /\
  type_e tenv Empty e t)
  ==>
  type_d_canon n tenv (Dlet locs p e)
    0 <| v := (alist_to_ns (tenv_add_tvs(( 0 : num)) bindings)); c := nsEmpty; t := nsEmpty |>) ∧
(!n tenv funs bindings tvs locs.
  (type_funs tenv (bind_var_list(( 0 : num)) bindings (bind_tvar tvs Empty)) funs bindings /\
  (! tvs' bindings'.
      type_funs tenv (bind_var_list(( 0 : num)) bindings' (bind_tvar tvs' Empty)) funs bindings' /\
      EVERY (λ(k,t).  set_tids_subset (count n) t) bindings'
      ==>
        EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings))))
  ==>
  type_d_canon n tenv (Dletrec locs funs)
  0 <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>) ∧
(!n type_identities tenv tdefs tenvT locs.
  (FOLDR MAX 0 (Tlist_num :: (Tbool_num :: prim_type_nums)) < n ∧
  type_identities = GENLIST (\i. i+n) (LENGTH tdefs) ∧
  check_ctor_tenv (nsAppend tenvT tenv.t) tdefs /\
  (tenvT = alist_to_ns (MAP2
                        (\ (tvs,tn,ctors) i .
                          (tn, (tvs, Tapp (MAP Tvar tvs) i)))
                        tdefs type_identities)))
  ==>
  type_d_canon n tenv (Dtype locs tdefs)
    (LENGTH tdefs)
    <| v := nsEmpty; c := (build_ctor_tenv (nsAppend tenvT tenv.t) tdefs type_identities); t := tenvT |>) ∧
(!n tenv tvs tn t locs.
  (check_freevars_ast tvs t /\
  check_type_names tenv.t t /\
  ALL_DISTINCT tvs)
  ==>
  type_d_canon n tenv (Dtabbrev locs tvs tn t)
    0
    <| v := nsEmpty; c := nsEmpty; t := (nsSing tn (tvs,type_name_subst tenv.t t)) |>) ∧
(!n tenv cn ts locs.
  (EVERY (check_freevars_ast []) ts /\
  EVERY (check_type_names tenv.t) ts)
  ==>
  type_d_canon n tenv (Dexn locs cn ts)
    0
    <| v := nsEmpty;
       c := (nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num));
       t := nsEmpty |>) ∧
(!n tenv mn ds decls tenv'.
  (type_ds_canon n tenv ds decls tenv')
  ==>
  type_d_canon n tenv (Dmod mn ds) decls (tenvLift mn tenv')) ∧
(!n tenv lds ds decls1 decls2 tenv1 tenv2.
  (type_ds_canon n tenv lds decls1 tenv1) ∧
  (type_ds_canon (n+decls1) (extend_dec_tenv tenv1 tenv) ds decls2 tenv2)
  ==>
  type_d_canon n tenv (Dlocal lds ds) (decls1 + decls2) tenv2) ∧
(!n tenv.
  T
  ==>
  type_ds_canon n tenv []
    0
    <| v := nsEmpty; c := nsEmpty; t := nsEmpty |>) ∧
(!n tenv d ds tenv1 tenv2 decls1 decls2.
  (type_d_canon n tenv d decls1 tenv1 /\
  type_ds_canon (n+decls1) (extend_dec_tenv tenv1 tenv) ds decls2 tenv2)
  ==>
  type_ds_canon n tenv (d::ds)
    (decls1 + decls2) (extend_dec_tenv tenv2 tenv1))
End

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

val _ = print "infer_d_complete_canon_typed=";
val _ = print_term (Parse.Term `
  (!d n tenv ids tenv' ienv st1.
   type_d_canon n tenv d ids tenv' ∧
   env_rel tenv ienv ∧
   inf_set_tids_ienv (count n) ienv ∧
   st1.next_id = n ∧ start_type_id ≤ n
   ⇒
   ?ienv' st2.
     env_rel tenv' ienv' ∧
     st2.next_id = st1.next_id + ids ∧
     infer_d ienv d st1 = (M_success ienv', st2)) ∧
  (!ds n tenv ids tenv' ienv st1.
   type_ds_canon n tenv ds ids tenv' ∧
   env_rel tenv ienv ∧
   inf_set_tids_ienv (count n) ienv ∧
   st1.next_id = n ∧ start_type_id ≤ n
   ⇒
   ?ienv' st2.
     env_rel tenv' ienv' ∧
     st2.next_id = st1.next_id + ids ∧
     infer_ds ienv ds st1 = (M_success ienv', st2))`);
val _ = print "\n";

val _ = print "infer_ds_complete_typed=";
val _ = print_term (Parse.Term `
  type_ds T tenv ds ids tenv' ∧
  env_rel tenv ienv ∧
  inf_set_tids_ienv (count st1.next_id) ienv ∧
  set_tids_tenv (count st1.next_id) tenv ∧
  DISJOINT ids (count st1.next_id) ∧
  start_type_id ≤ st1.next_id
  ⇒
  ∃g mapped_tenv' ienv' st2.
    infer_ds ienv ds st1 = (M_success ienv', st2) ∧
    tenv_equiv (remap_tenv g tenv') mapped_tenv' ∧
    env_rel mapped_tenv' ienv' ∧
    st2.next_id = st1.next_id + CARD ids`);
val _ = print "\n";
