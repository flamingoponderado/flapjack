(* Typed captures for the typeSysProps reviewed rows (task 273). *)
load "preamble";
load "typeSysPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble typeSysPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy="typeSysProps",Name=name} of
    NONE => print (label ^ "=<not found in typeSysProps>\n")
  | SOME (th,_) => show label th;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = show "tenv_val_ok_nsEmpty_typed" typeSysPropsTheory.tenv_val_ok_nsEmpty;
val _ = show "tenv_ctor_ok_nsEmpty_typed" typeSysPropsTheory.tenv_ctor_ok_nsEmpty;
val _ = show "tenv_abbrev_ok_nsEmpty_typed" typeSysPropsTheory.tenv_abbrev_ok_nsEmpty;
val _ = show "tenv_ok_empty_typed" typeSysPropsTheory.tenv_ok_empty;
val _ = show "unchanged_tenv_typed" typeSysPropsTheory.unchanged_tenv;
val _ = emit "deBruijn_subst_tenvE_def_typed" "deBruijn_subst_tenvE_def";
val _ = emit "db_merge_def_typed" "db_merge_def";
val _ = emit "bind_tvar_rewrites_typed" "bind_tvar_rewrites";
val _ = emit "bind_tvar0_typed" "bind_tvar0";
val _ = emit "tveLookup_subst_none_typed" "tveLookup_subst_none";
val _ = emit "tveLookup_db_merge_none_typed" "tveLookup_db_merge_none";
val _ = emit "tveLookup_inc_none_typed" "tveLookup_inc_none";
val _ = emit "bind_var_list_append_typed" "bind_var_list_append";
val _ = emit "num_tvs_bind_var_list_typed" "num_tvs_bind_var_list";
val _ = emit "tveLookup_bvl_typed" "tveLookup_bvl";
val _ = emit "num_tvs_db_merge_typed" "num_tvs_db_merge";
val _ = emit "num_tvs_deBruijn_subst_tenvE_typed" "num_tvs_deBruijn_subst_tenvE";
val _ = emit "tenv_val_exp_ok_db_merge_typed" "tenv_val_exp_ok_db_merge";
val _ = emit "deBruijn_inc0_typed" "deBruijn_inc0";
val _ = emit "deBruijn_inc_deBruijn_inc_typed" "deBruijn_inc_deBruijn_inc";
val _ = emit "nil_deBruijn_inc_typed" "nil_deBruijn_inc";
val _ = emit "nil_deBruijn_subst_typed" "nil_deBruijn_subst";
val _ = emit "type_pes_def_typed" "type_pes_def";
val _ = emit "type_es_list_rel_typed" "type_es_list_rel";
val _ = emit "add_tenvE_nsAppend_typed" "add_tenvE_nsAppend";
val _ = emit "type_ds_empty_typed" "type_ds_empty";
val _ = emit "extend_dec_tenv_assoc_typed" "extend_dec_tenv_assoc";
val _ = emit "type_ctor_long_typed" "type_ctor_long";
val _ = emit "deBruijn_subst_id_typed" "deBruijn_subst_id";
val _ = emit "type_ps_length_typed" "type_ps_length";
val _ = emit "tenv_abbrev_ok_merge_typed" "tenv_abbrev_ok_merge";
val _ = emit "tenv_ctor_ok_merge_typed" "tenv_ctor_ok_merge";
val _ = emit "nsLookup_add_tenvE1_typed" "nsLookup_add_tenvE1";
val _ = emit "nsLookup_add_tenvE2_typed" "nsLookup_add_tenvE2";
val _ = emit "nsLookup_add_tenvE3_typed" "nsLookup_add_tenvE3";
val _ = emit "db_merge_bvl_typed" "db_merge_bvl";
val _ = emit "tveLookup_add_inc_typed" "tveLookup_add_inc";
val _ = emit "tveLookup_db_merge_some_typed" "tveLookup_db_merge_some";
val _ = emit "ctMap_ok_lookup_typed" "ctMap_ok_lookup";
val _ = emit "tenv_ctor_ok_lookup_typed" "tenv_ctor_ok_lookup";
val _ = emit "tenv_val_ok_add_tenvE_typed" "tenv_val_ok_add_tenvE";
val _ = emit "add_tenvE_bvl_typed" "add_tenvE_bvl";
val _ = emit "check_freevars_subst_list_typed" "check_freevars_subst_list";
val _ = emit "deBruijn_subst_freevars_typed" "deBruijn_subst_freevars";
val _ = emit "type_ds_sing_typed" "type_ds_sing";
val _ = emit "tveLookup_freevars_typed" "tveLookup_freevars";
val _ = emit "deBruijn_subst_E_bvl_typed" "deBruijn_subst_E_bvl";
val _ = emit "subst_inc_cancel_typed" "subst_inc_cancel";
val _ = emit "tveLookup_inc_some_typed" "tveLookup_inc_some";
val _ = emit "tveLookup_no_tvs_typed" "tveLookup_no_tvs";

(* Remaining typeSysProps rules (task 273). *)
val _ = emit "tenv_names_def_typed" "tenv_names_def";
val _ = emit "lookup_tenv_names_typed" "lookup_tenv_names";
val _ = emit "tenv_names_bind_var_list_typed" "tenv_names_bind_var_list";
val _ = emit "tenv_names_bind_var_list2_typed" "tenv_names_bind_var_list2";
val _ = emit "tid_exn_not_typed" "tid_exn_not";
val _ = emit "tid_exn_to_tc_11_typed" "tid_exn_to_tc_11";
val _ = emit "type_d_mod_typed" "type_d_mod";
val _ = emit "type_ds_mod_typed" "type_ds_mod";
val _ = emit "type_no_dup_mods_typed" "type_no_dup_mods";
val _ = emit "type_no_dup_top_types_typed" "type_no_dup_top_types";
val _ = emit "type_specs_no_mod_typed" "type_specs_no_mod";
val _ = emit "type_prog_empty_typed" "type_prog_empty";
val _ = emit "type_prog_sing_typed" "type_prog_sing";
val _ = emit "type_top_closed_typed" "type_top_closed";
val _ = emit "type_prog_check_uniq_typed" "type_prog_check_uniq";
val _ = emit "type_top_check_uniq_typed" "type_top_check_uniq";
val _ = emit "type_d_check_uniq_typed" "type_d_check_uniq";
val _ = emit "decls_ok_union_typed" "decls_ok_union";
val _ = emit "type_ds_decls_ok_typed" "type_ds_decls_ok";
val _ = emit "type_prog_decls_ok_typed" "type_prog_decls_ok";
val _ = emit "type_top_decls_ok_typed" "type_top_decls_ok";
val _ = emit "consistent_ctMap_disjoint_typed" "consistent_ctMap_disjoint";
val _ = emit "consistent_ctMap_union_typed" "consistent_ctMap_union";
val _ = emit "consistent_ctMap_union2_typed" "consistent_ctMap_union2";
val _ = emit "consistent_decls_add_mod_typed" "consistent_decls_add_mod";
val _ = emit "consistent_decls_union_typed" "consistent_decls_union";
val _ = emit "consistent_decls_union2_typed" "consistent_decls_union2";
val _ = emit "ctMap_ok_type_decs_typed" "ctMap_ok_type_decs";
val _ = emit "type_def_to_ctMap_def_typed" "type_def_to_ctMap_def";
val _ = emit "mem_type_def_to_ctMap_typed" "mem_type_def_to_ctMap";
val _ = emit "type_def_to_ctMap_mem_typed" "type_def_to_ctMap_mem";
val _ = emit "check_ctor_tenv_EVERY_typed" "check_ctor_tenv_EVERY";
val _ = emit "check_ctor_tenv_type_decs_to_ctMap_typed" "check_ctor_tenv_type_decs_to_ctMap";
val _ = emit "check_signature_tenv_ok_typed" "check_signature_tenv_ok";
val _ = emit "nsMap_build_ctor_tenv_typed" "nsMap_build_ctor_tenv";
val _ = emit "type_op_cases_typed" "type_op_cases";
val _ = emit "type_d_tenv_ok_typed" "type_d_tenv_ok";
val _ = emit "type_d_tenv_ok_helper_typed" "type_d_tenv_ok_helper";
val _ = emit "tveLookup_subst_some_typed" "tveLookup_subst_some";
val _ = emit "type_subst_deBruijn_inc_list_typed" "type_subst_deBruijn_inc_list";
val _ = emit "type_subst_deBruijn_subst_list_typed" "type_subst_deBruijn_subst_list";
val _ = emit "deBruijn_subst2_typed" "deBruijn_subst2";
val _ = emit "type_e_subst_lem3_typed" "type_e_subst_lem3";
val _ = emit "check_freevars_subst_typed" "check_freevars_subst";
val _ = emit "type_v_freevars_typed" "type_v_freevars";
val _ = emit "type_p_subst_typed" "type_p_subst";
val _ = emit "type_subst_typed" "type_subst";
val _ = emit "type_e_subst_typed" "type_e_subst";
val _ = emit "type_funs_find_recfun_typed" "type_funs_find_recfun";
val _ = emit "type_funs_lookup_typed" "type_funs_lookup";
val _ = emit "type_funs_tenv_exp_ok_typed" "type_funs_tenv_exp_ok";
val _ = emit "tenv_val_exp_ok_bvl_tvs_typed" "tenv_val_exp_ok_bvl_tvs";
val _ = emit "type_funs_Tfn_typed" "type_funs_Tfn";
val _ = emit "type_funs_distinct_typed" "type_funs_distinct";
val _ = emit "type_recfun_lookup_typed" "type_recfun_lookup";
val _ = emit "type_pes_cons_typed" "type_pes_cons";
val _ = emit "type_p_bvl_typed" "type_p_bvl";
val _ = emit "type_p_tenvV_indep_typed" "type_p_tenvV_indep";
val _ = emit "type_specs_tenv_ok_typed" "type_specs_tenv_ok";
val _ = emit "type_sound_inv_closed_typed" "type_sound_inv_closed";
val _ = emit "ctMap_ok_merge_imp_typed" "ctMap_ok_merge_imp";
val _ = emit "ctMap_ok_type_defs_typed" "ctMap_ok_type_defs";
val _ = emit "union_decls_assoc_typed" "union_decls_assoc";
val _ = emit "union_decls_sym_typed" "union_decls_sym";
val _ = emit "union_decls_mods_typed" "union_decls_mods";
val _ = show_term "deBuijn_inc_lem1_typed"
  (Parse.Term `!sk i2 (t :t) i1. deBruijn_inc sk i1 (deBruijn_inc 0 (sk + i2) t) =
     deBruijn_inc 0 (i1 + (sk + i2)) t`);
val _ = show_term "check_freevars_lem_typed"
  (Parse.Term `!(l :num) (tvs' :mlstring list) (t :t).
     check_freevars l tvs' t ==>
     !(targs :t list) (n1 :num) (tvs :num).
       (l = n1 + LENGTH targs) /\
       EVERY (check_freevars tvs tvs') targs ==>
       check_freevars (n1 + tvs) tvs'
         (deBruijn_subst n1 (MAP (deBruijn_inc 0 n1) targs) t)`);
val _ = show_term "type_subst_deBruijn_inc_single_typed"
  (Parse.Term `!(s :mlstring |-> t) (t :t) (ts :t list) (tvs :mlstring list)
      (inc :num) (sk :num).
     (LENGTH tvs = LENGTH ts) /\
     (s = alist_to_fmap (ZIP (tvs,ts))) /\
     check_freevars 0 tvs t ==>
     (deBruijn_inc sk inc (type_subst s t) =
      type_subst (alist_to_fmap (ZIP (tvs, MAP (\t. deBruijn_inc sk inc t) ts))) t)`);
val _ = show_term "type_subst_deBruijn_subst_single_typed"
  (Parse.Term `!(s :mlstring |-> t) (t :t) (tvs :mlstring list) (tvs' :'a)
      (ts :t list) (ts' :t list) (inc :num).
     (LENGTH tvs = LENGTH ts) /\
     check_freevars 0 tvs t /\
     (s = alist_to_fmap (ZIP (tvs,ts))) ==>
     (deBruijn_subst inc ts' (type_subst (alist_to_fmap (ZIP (tvs,ts))) t) =
      type_subst (alist_to_fmap (ZIP (tvs,MAP (\t. deBruijn_subst inc ts' t) ts))) t)`);
val _ = show_term "o_f_FRANGE2_typed"
  (Parse.Term `!(y :'a) (f :'b -> 'a) (g :'c |-> 'b).
     (?x. y = f x /\ x IN FRANGE g) ==> y IN FRANGE (f o_f g)`);
val _ = show_term "all_distinct_map_fst_lemma_typed"
  (Parse.Term `!(l :('a # 'b) list) (v :'b).
     ALL_DISTINCT (MAP (\(x,y). x) l) ==>
     ALL_DISTINCT (MAP (\(x,y). (x, v)) l)`);
val _ = show_term "type_e_subst_lem5_typed"
  (Parse.Term `(!t n inc n' targs.
     deBruijn_inc n inc
       (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs) t) =
     deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs)
       (deBruijn_inc n inc t)) ∧
   (!ts n inc n' targs.
     MAP (deBruijn_inc n inc)
       (MAP (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs)) ts) =
     MAP (deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs))
       (MAP (deBruijn_inc n inc) ts))`);
val _ = emit "union_decls_empty_typed" "union_decls_empty";

(* Local typeSysProps statements replayed verbatim from the source. *)
val _ = show_term "type_e_subst_lem7_typed"
  (Parse.Term `
    (!t sk targs targs' tvs' tvs''.
    (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs t) =
     deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)
       (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs') t))) ∧
   (!ts sk targs targs' tvs' tvs''.
    (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
    (MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs))
         (MAP (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs')) ts))))`);
val _ = show_term "type_e_subst_lem_typed"
  (Parse.Term `
    ∀tenv tenvE e t targs tvs targs'.
    type_e tenv (Bind_name x 0 t1 (bind_tvar (LENGTH targs) tenvE)) e t ∧
    num_tvs tenvE = 0 ∧
    tenv_abbrev_ok tenv.t ∧
    tenv_ctor_ok tenv.c ∧
    tenv_val_ok tenv.v ∧
    tenv_val_exp_ok (bind_tvar (LENGTH targs) tenvE) ∧
    EVERY (check_freevars tvs []) targs ∧
    check_freevars (LENGTH targs) [] t1
    ⇒
    type_e tenv (Bind_name x 0 (deBruijn_subst 0 targs t1) (bind_tvar tvs tenvE)) e (deBruijn_subst 0 targs t)`);
val _ = show_term "fupdate2_union_typed"
  (Parse.Term `!m a1 a2. m |++ a1 |++ a2 = FEMPTY |++ a2 ⊌ (m |++ a1)`);
val _ = show_term "remove_lambda_prod_typed"
  (Parse.Term `(\(x,y). P x y) = (\xy. P (FST xy) (SND xy))`);
val type_subst_lem1 =
  (GEN_ALL o
   SIMP_RULE (srw_ss()++ARITH_ss) [] o
   Q.SPECL [`[]`, `t`, `0`, `targs`, `tvs`] o
   SIMP_RULE (srw_ss()) [GSYM RIGHT_FORALL_IMP_THM])
  check_freevars_subst;
val _ = show "type_subst_lem1_typed" type_subst_lem1;
