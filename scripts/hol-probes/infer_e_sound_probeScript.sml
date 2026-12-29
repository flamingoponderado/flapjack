(* Typed replay captures of the sub_completion lemmas in infer_eSoundScript.sml. *)
load "inferPropsTheory";
load "namespacePropsTheory";
load "primTypesTheory";
load "typeSysPropsTheory";
load "semanticPrimitivesTheory";
load "semanticPrimitivesPropsTheory";
load "ml_monadBaseTheory";
load "preamble";
load "infer_eSoundTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferPropsTheory inferTheory typeSystemTheory primTypesTheory
  semanticPrimitivesTheory unifyTheory typeSysPropsTheory namespacePropsTheory;
val _ = new_theory "flapjack_infer_e_sound_replay";
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val probe_convert_t_def = tDefine "probe_convert_t" `
  (probe_convert_t (Infer_Tvar_db n) = Tvar_db n) ∧
  (probe_convert_t (Infer_Tapp ts tc) = Tapp (MAP probe_convert_t ts) tc)`
  (WF_REL_TAC `measure infer_t_size` >> rw [] >>
   induct_on `ts` >> rw [infer_tTheory.infer_t_size_def] >> res_tac >> decide_tac);

val probe_convert_env_def = Define `
  probe_convert_env s env =
    MAP (\(x,t). (x, probe_convert_t (t_walkstar s t))) env`;

val sub_completion_unify_replay = Q.prove(
  `!st t1 t2 s1 n ts s2 n.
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

val sub_completion_infer_es_replay = Q.prove(
  `!l cenv es st1 t st2 n ts2 s.
    infer_es l cenv es st1 = (M_success t, st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    ⇒
    ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s`,
  induct_on `es` >>
  rw [infer_e_def, success_eqns] >-
    metis_tac [APPEND] >>
  res_tac >>
  imp_res_tac sub_completion_infer_replay >>
  metis_tac [APPEND_ASSOC]);
val _ = show "sub_completion_infer_es_typed" sub_completion_infer_es_replay;

val sub_completion_infer_funs_replay = Q.prove(
  `!l ienv funs st1 t st2 n ts2 s.
    infer_funs l ienv funs st1 = (M_success t, st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    ⇒
    ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s`,
  induct_on `funs` >>
  rw [infer_e_def, success_eqns] >-
    metis_tac [APPEND] >>
  PairCases_on `h` >>
  fs [infer_e_def, success_eqns] >>
  res_tac >>
  imp_res_tac sub_completion_infer_replay >>
  fs [] >>
  metis_tac [sub_completion_more_vars_replay, APPEND_ASSOC]);
val _ = show "sub_completion_infer_funs_typed" sub_completion_infer_funs_replay;

val sub_completion_apply_replay = Q.prove(
  `!n uvars s1 ts s2 t1 t2.
    t_wfs s1 ∧
    (t_walkstar s1 t1 = t_walkstar s1 t2) ∧
    sub_completion n uvars s1 ts s2
    ⇒
    (t_walkstar s2 t1 = t_walkstar s2 t2)`,
  rw [sub_completion_def] >>
  pop_assum (fn _ => all_tac) >>
  pop_assum (fn _ => all_tac) >>
  pop_assum mp_tac >>
  pop_assum mp_tac >>
  pop_assum mp_tac >>
  Q.SPEC_TAC (`s1`, `s1`) >>
  induct_on `ts` >>
  rw [pure_add_constraints_def] >-
    metis_tac [] >>
  Cases_on `h` >>
  fs [pure_add_constraints_def] >>
  fs [] >>
  metis_tac [t_unify_apply2, t_unify_wfs]);
val _ = show "sub_completion_apply_typed" sub_completion_apply_replay;

val sub_completion_apply_list_replay = Q.prove(
  `!n uvars s1 ts s2 ts1 ts2.
    t_wfs s1 ∧
    (MAP (t_walkstar s1) ts1 = MAP (t_walkstar s1) ts2) ∧
    sub_completion n uvars s1 ts s2
    ⇒
    (MAP (t_walkstar s2) ts1 = MAP (t_walkstar s2) ts2)`,
  induct_on `ts1` >>
  rw [] >>
  Cases_on `ts2` >>
  fs [] >>
  metis_tac [sub_completion_apply_replay]);
val _ = show "sub_completion_apply_list_typed" sub_completion_apply_list_replay;

val sub_completion_infer_p_replay = Q.prove(
  `(!l cenv p st t env st' tvs extra_constraints s.
    infer_p l cenv p st = (M_success (t,env), st') ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    ?ts. sub_completion tvs st.next_uvar st.subst (ts++extra_constraints) s) ∧
  (!l cenv ps st ts env st' tvs extra_constraints s.
    infer_ps l cenv ps st = (M_success (ts,env), st') ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    ?ts. sub_completion tvs st.next_uvar st.subst (ts++extra_constraints) s)`,
  ho_match_mp_tac infer_p_ind >>
  rw [infer_p_def, success_eqns, remove_pair_lem] >>
  fs []
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- (PairCases_on `v'` >>
      fs [] >>
      metis_tac [APPEND_ASSOC, APPEND, sub_completion_more_vars_replay])
  >- (imp_res_tac sub_completion_add_constraints_replay >>
      PairCases_on `v''` >>
      fs [] >>
      metis_tac [APPEND_ASSOC, APPEND, sub_completion_more_vars_replay,ADD_COMM])
  >- (PairCases_on `v'` >>
      fs [] >>
      metis_tac [APPEND_ASSOC, APPEND, sub_completion_more_vars_replay])
  >- (PairCases_on `v'` >>
      fs [] >>
      metis_tac [APPEND_ASSOC, APPEND, sub_completion_more_vars_replay])
  >- (
    imp_res_tac type_name_check_subst_state >>
    fs [] >>
    imp_res_tac sub_completion_unify2_replay >>
    metis_tac [APPEND_ASSOC, APPEND, sub_completion_more_vars_replay])
  >- metis_tac [APPEND, sub_completion_more_vars_replay]
  >- (PairCases_on `v'` >>
      PairCases_on `v''` >>
      fs [] >>
      metis_tac [APPEND_ASSOC]));
val _ = show "sub_completion_infer_p_typed" sub_completion_infer_p_replay;

val sub_completion_infer_pes_replay = Q.prove(
  `!l ienv pes t1 t2 st1 t st2 n ts2 s.
    infer_pes l ienv pes t1 t2 st1 = (M_success (), st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    ⇒
    ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s`,
  induct_on `pes` >>
  rw [infer_e_def, success_eqns] >-
    metis_tac [APPEND] >>
  PairCases_on `h` >>
  fs [infer_e_def, success_eqns] >>
  PairCases_on `v'` >>
  fs [infer_e_def, success_eqns] >>
  rw [] >>
  res_tac >>
  fs [] >>
  imp_res_tac sub_completion_unify2_replay >>
  imp_res_tac sub_completion_infer_replay >>
  fs [] >>
  imp_res_tac sub_completion_unify2_replay >>
  imp_res_tac sub_completion_infer_p_replay >>
  fs [] >>
  metis_tac [APPEND, APPEND_ASSOC]);
val _ = show "sub_completion_infer_pes_typed" sub_completion_infer_pes_replay;

val check_t_to_check_freevars_replay = Q.prove(
  `!tvs (n:num set) t. check_t tvs {} t ⇒ check_freevars tvs [] (probe_convert_t t)`,
  ho_match_mp_tac check_t_ind >>
  rw [check_t_def, check_freevars_def, probe_convert_t_def, EVERY_MAP] >>
  fs [EVERY_MEM]);

val sub_completion_check_replay = Q.prove(
  `!tvs m s uvar s' extra_constraints.
    sub_completion m (uvar + tvs) s' extra_constraints s
    ⇒ EVERY (\n. check_freevars m []
        (probe_convert_t (t_walkstar s (Infer_Tuvar (uvar + n))))) (COUNT_LIST tvs)`,
  induct_on `tvs` >>
  rw [sub_completion_def, COUNT_LIST_SNOC, EVERY_SNOC] >>
  fs [sub_completion_def] >|
  [qpat_x_assum `!m' s. P m' s` match_mp_tac >>
       rw [] >>
       qexists_tac `s'` >>
       qexists_tac `extra_constraints` >>
       rw [] >>
       full_simp_tac (srw_ss()++ARITH_ss) [SUBSET_DEF],
   fs [SUBSET_DEF] >>
       `uvar+tvs < uvar + SUC tvs`
              by full_simp_tac (srw_ss()++ARITH_ss) [SUBSET_DEF] >>
       metis_tac [check_t_to_check_freevars_replay,ADD_COMM]]);
val _ = show "sub_completion_check_typed" sub_completion_check_replay;

val letrec_lemma_replay = Q.prove(
  `!funs funs_ts s st.
    (MAP (\n. probe_convert_t (t_walkstar s (Infer_Tuvar (st.next_uvar + n))))
       (COUNT_LIST (LENGTH funs)) =
     MAP (\t. probe_convert_t (t_walkstar s t)) funs_ts)
    ⇒
    (MAP2 (\(f,x,e) t. (f,t)) funs
       (MAP (\n. probe_convert_t (t_walkstar s (Infer_Tuvar (st.next_uvar + n))))
          (COUNT_LIST (LENGTH funs))) =
     MAP2 (\(x,y,z) t. (x,probe_convert_t (t_walkstar s t))) funs funs_ts)`,
  induct_on `funs` >>
  srw_tac[] [] >>
  cases_on `funs_ts` >>
  fsrw_tac[] [COUNT_LIST_def] >>
  srw_tac[] [] >|
  [PairCases_on `h` >>
       rw [],
   qpat_x_assum `!x. P x` match_mp_tac >>
       qexists_tac `st with next_uvar := st.next_uvar + 1` >>
       fsrw_tac[] [MAP_MAP_o, combinTheory.o_DEF, DECIDE ``x + SUC y = x + 1 + y``]]);
val _ = show "letrec_lemma_typed" letrec_lemma_replay;

val map_zip_lem_replay = Q.prove(
  `!funs ts.
    (LENGTH funs = LENGTH ts)
    ⇒
    (MAP (\x. FST ((\((x',y,z),t). (x',probe_convert_t (t_walkstar s t))) x))
       (ZIP (funs,ts)) =
     MAP FST funs)`,
  induct_on `funs` >>
  rw [] >>
  cases_on `ts` >>
  fs [] >>
  PairCases_on `h` >>
  rw []);
val _ = show "map_zip_lem_typed" map_zip_lem_replay;

val infer_deBruijn_subst_walkstar_replay = Q.prove(
  `!ts t s.
    t_wfs s ⇒
    t_walkstar s (infer_deBruijn_subst (MAP (t_walkstar s) ts) t)
    =
    t_walkstar s (infer_deBruijn_subst ts t)`,
  gen_tac \\ ho_match_mp_tac infer_tTheory.infer_t_ind
  >> rw [infer_deBruijn_subst_alt, EL_MAP]
  >- metis_tac [SUBMAP_REFL, t_walkstar_idempotent]
  >> rw [t_walkstar_eqn1, MAP_EQ_EVERY2, LIST_REL_EL_EQN]
  >> `MEM (EL n l) l` by (rw [MEM_EL] >> metis_tac [])
  >> first_x_assum drule
  >> disch_then drule
  >> simp [EL_MAP]);
val _ = show "infer_deBruijn_subst_walkstar_typed" infer_deBruijn_subst_walkstar_replay;

val word_tc_cases_replay = Q.prove(
  `(word_tc wz = Tword8_num ⇔ wz = W8) ∧
   (word_tc wz = Tword64_num ⇔ wz = W64)`,
  Cases_on `wz` >> rw [word_tc_def, Tword8_num_def, Tword64_num_def]);
val _ = show "word_tc_cases_typed" word_tc_cases_replay;

val constrain_op_sub_completion_replay = Q.prove(
  `sub_completion (num_tvs tenv) st.next_uvar st.subst extra_constraints s ∧
   constrain_op l op ts st' = (M_success t,st)
   ⇒
   ∃c. sub_completion (num_tvs tenv) st'.next_uvar st'.subst c s`,
  rw [] >>
  fs [constrain_op_success] >>
  every_case_tac >>
  fs [success_eqns] >>
  TRY pairarg_tac >>
  gvs [CaseEq"bool", success_eqns] >>
  rw [] >>
  fs [infer_st_rewrs, success_eqns] >>
  PROVE_TAC [sub_completion_unify2_replay, sub_completion_unify_replay,
             sub_completion_add_constraints_replay]);
val _ = show "constrain_op_sub_completion_typed" constrain_op_sub_completion_replay;

val binop_tac_probe =
 imp_res_tac infer_e_wfs >>
 imp_res_tac t_unify_wfs >>
 fsrw_tac[] [] >>
 imp_res_tac sub_completion_unify2_replay >>
 imp_res_tac sub_completion_infer_replay >>
 fsrw_tac[] [] >>
 res_tac >>
 fsrw_tac[] [] >>
 imp_res_tac t_unify_apply >>
 imp_res_tac sub_completion_apply_replay >>
 imp_res_tac t_unify_wfs >>
 imp_res_tac sub_completion_wfs >>
 fsrw_tac[] [t_walkstar_eqn, t_walk_eqn, probe_convert_t_def, deBruijn_inc_def,
   check_t_def] >>
 srw_tac[] [type_op_cases, Tint_def, Tstring_def, Tref_def, Tfn_def, Texn_def,
   Tchar_def, word_tc_cases_replay] >>
 metis_tac [MAP, infer_e_next_uvar_mono, check_env_more,
   astTheory.word_size_nchotomy];

val constrain_op_sound_replay = Q.prove(
  `t_wfs st.subst ∧
   sub_completion (num_tvs tenv) st'.next_uvar st'.subst c s ∧
   constrain_op l op ts st = (M_success t,st')
   ⇒
   type_op op (MAP (probe_convert_t o t_walkstar s) ts)
     (probe_convert_t (t_walkstar s t))`,
  fs[constrain_op_success] >>
  rw [] >>
  fs [fresh_uvar_def,infer_st_rewrs,Tchar_def,Tword64_def] >> rw[] >>
  TRY pairarg_tac >>
  fs [success_eqns] >~
  [‘Test t1 t2’] >-
   (Cases_on ‘t1’ \\ Cases_on ‘t2’ using semanticPrimitivesPropsTheory.prim_type_cases
    \\ binop_tac_probe)
  >~ [‘FromTo p1 p2’] >- (
    Cases_on ‘p1’ using semanticPrimitivesPropsTheory.prim_type_cases
    \\ Cases_on ‘p2’ using semanticPrimitivesPropsTheory.prim_type_cases
    \\ gvs[supported_conversion_def]
    \\ binop_tac_probe )
  >~ [‘Arith a p’] >- (
    gvs[CaseEq"option",CaseEq"bool",failwith_def,
        ml_monadBaseTheory.st_ex_bind_def,ml_monadBaseTheory.st_ex_return_def,
        CaseEq"exc",CaseEq"prod"]
    \\ Cases_on`a` \\ Cases_on ‘p’ using semanticPrimitivesPropsTheory.prim_type_cases
    \\ gvs[supported_arith_def,LENGTH_EQ_NUM_compute, REPLICATE_compute,
           add_constraints_def, ml_monadBaseTheory.st_ex_bind_def,
           CaseEq"prod",CaseEq"exc",
           ml_monadBaseTheory.st_ex_return_def,add_constraint_def,CaseEq"option"]
    \\ binop_tac_probe )
  \\ binop_tac_probe);
val _ = show "constrain_op_sound_typed" constrain_op_sound_replay;

val convert_t_subst_replay = Q.prove(
  `(!t tvs ts'. LENGTH tvs = LENGTH ts' ∧ check_freevars 0 tvs t ⇒
      probe_convert_t (infer_type_subst (ZIP (tvs,ts')) t) =
      type_subst (alist_to_fmap (ZIP (tvs, MAP probe_convert_t ts'))) t) ∧
   (!ts tvs ts'. LENGTH tvs = LENGTH ts' ∧ EVERY (check_freevars 0 tvs) ts ⇒
      MAP probe_convert_t (MAP (infer_type_subst (ZIP (tvs,ts'))) ts) =
      MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP probe_convert_t ts')))) ts)`,
  ho_match_mp_tac t_induction >>
  rw [check_freevars_def, probe_convert_t_def, type_subst_def, infer_type_subst_alt] >|
  [full_case_tac >> full_case_tac >> fs [ALOOKUP_FAILS] >>
   imp_res_tac ALOOKUP_MEM >> REPEAT (pop_assum mp_tac) >> rw [MAP_ZIP] >>
   REPEAT (pop_assum mp_tac) >> Q.SPEC_TAC (`tvs`,`tvs`) >> induct_on `ts'` >>
   rw [] >> cases_on `tvs` >> fs [] >> metis_tac [optionTheory.SOME_11],
   metis_tac []]);

val check_freevars_empty_convert_unconvert_id_replay = Q.prove(
  `!t. check_freevars n [] t ⇒ probe_convert_t (unconvert_t t) = t`,
  ho_match_mp_tac unconvert_t_ind >>
  rw [] >> fs [unconvert_t_def, probe_convert_t_def, check_freevars_def] >>
  fs [MAP_MAP_o, MAP_EQ_ID, EVERY_MEM]);

val infer_type_subst_nil_replay = Q.prove(
  `(∀t. check_freevars n [] t ⇒ infer_type_subst [] t = unconvert_t t) ∧
   (∀ts. EVERY (check_freevars n []) ts ⇒ MAP (infer_type_subst []) ts = MAP unconvert_t ts)`,
  ho_match_mp_tac (TypeBase.induction_of ``:t``) >>
  rw [infer_type_subst_alt, unconvert_t_def, check_freevars_def] >>
  fsrw_tac [boolSimps.ETA_ss] []);

val infer_p_sound_replay = Q.prove(
  `(!l ienv p st t tenv env st' tvs extra_constraints s.
    infer_p l ienv p st = (M_success (t,env), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_p tvs tenv p (probe_convert_t (t_walkstar s t))
      (probe_convert_env s env)) ∧
  (!l ienv ps st ts tenv env st' tvs extra_constraints s.
    infer_ps l ienv ps st = (M_success (ts,env), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_ps tvs tenv ps (MAP (probe_convert_t o t_walkstar s) ts)
      (probe_convert_env s env))`,
  ho_match_mp_tac infer_p_ind >>
  rw [infer_p_def, success_eqns, remove_pair_lem] >>
  rw [Once type_p_cases, probe_convert_env_def] >>
  imp_res_tac sub_completion_wfs >>
  fs [] >>
  rw [t_walkstar_eqn1, probe_convert_t_def, Tint_def, Tstring_def, Tchar_def] >>
  imp_res_tac type_name_check_subst_thm >>
  imp_res_tac type_name_check_subst_state >>
  fs []
  >- (match_mp_tac check_t_to_check_freevars_replay >>
      rw [] >>
      fs [sub_completion_def] >>
      qpat_x_assum `!uv. uv ∈ FDOM s ⇒ P uv` match_mp_tac >>
      fs [count_def, SUBSET_DEF])
  >- (match_mp_tac check_t_to_check_freevars_replay >>
      rw [] >>
      fs [sub_completion_def] >>
      qpat_x_assum `!uv. uv ∈ FDOM s ⇒ P uv` match_mp_tac >>
      fs [count_def, SUBSET_DEF])
  >- (`?ts env. v' = (ts,env)` by (PairCases_on `v'` >> metis_tac []) >>
      `t_wfs s` by metis_tac [infer_p_wfs] >>
      rw [t_walkstar_eqn1, probe_convert_t_def, Tref_def] >>
      fs [probe_convert_env_def] >>
      metis_tac [MAP_MAP_o])
  >- (`?ts env. v'' = (ts,env)` by (PairCases_on `v''` >> metis_tac []) >>
      `?tvs ts tn. v' = (tvs,ts,tn)` by (PairCases_on `v'` >> metis_tac []) >>
      rw [] >>
      `type_ps tvs tenv ps (MAP (probe_convert_t o t_walkstar s) ts)
         (probe_convert_env s env)`
        by metis_tac [sub_completion_add_constraints_replay,
          sub_completion_more_vars_replay, ADD_COMM] >>
      rw [] >>
      `t_wfs s` by metis_tac [sub_completion_wfs, infer_p_wfs,
        pure_add_constraints_wfs] >>
      rw [probe_convert_t_def, t_walkstar_eqn1, MAP_MAP_o, combinTheory.o_DEF,
          EVERY_MAP, LENGTH_COUNT_LIST] >>
      fs [] >- (
        qpat_x_assum`_ + _ = (_:num)`(assume_tac o ONCE_REWRITE_RULE[ADD_COMM] o SYM)
        \\ fsrw_tac[][]
        \\ drule sub_completion_check_replay
        \\ simp[] ) >>
      `t_wfs st'''.subst` by metis_tac [infer_p_wfs] >>
      imp_res_tac pure_add_constraints_apply >>
      pop_assum (fn _ => all_tac) >>
      pop_assum (fn _ => all_tac) >>
      pop_assum mp_tac >>
      rw [MAP_ZIP] >>
      `t_wfs st'.subst` by metis_tac [pure_add_constraints_wfs] >>
      imp_res_tac sub_completion_apply_list_replay >>
      NTAC 6 (pop_assum (fn _ => all_tac)) >>
      pop_assum mp_tac >>
      rw [ONCE_REWRITE_RULE[ADD_COMM](CONJUNCT2 subst_infer_subst_swap)] >>
      `EVERY (check_freevars 0 tvs') ts'` by metis_tac [tenv_ctor_ok_lookup] >>
      rw [] >>
      fs [probe_convert_env_def] >>
      metis_tac [convert_t_subst_replay, LENGTH_COUNT_LIST, LENGTH_MAP,
                 MAP_MAP_o, combinTheory.o_DEF])
  >- (`?ts env. v' = (ts,env)` by (PairCases_on `v'` >> metis_tac []) >>
      `t_wfs s` by metis_tac [infer_p_wfs] >>
      rw [t_walkstar_eqn1, probe_convert_t_def, Tref_def] >>
      fs [probe_convert_env_def] >>
      metis_tac [])
  >- (`?ts env. v' = (ts,env)` by (PairCases_on `v'` >> metis_tac []) >>
      `t_wfs s` by metis_tac [infer_p_wfs] >>
      rw [t_walkstar_eqn1, probe_convert_t_def, Tref_def] >>
      fs [probe_convert_env_def] >>
      metis_tac [])
  >- (drule (hd (CONJUNCTS infer_p_wfs)) >>
      disch_then drule >>
      rw [] >>
      drule t_unify_apply >>
      disch_then drule >>
      rw [] >>
      drule t_unify_wfs >>
      disch_then drule >>
      rw [] >>
      drule sub_completion_apply_replay >>
      rpt (disch_then drule) >>
      rw [] >>
      drule check_freevars_type_name_subst >>
      rpt (disch_then drule) >>
      disch_then(qspec_then`0n` assume_tac)>>
      rw [] >>
      drule (hd (CONJUNCTS infer_type_subst_nil_replay)) >>
      rw [] >> fs [] >>
      `check_t 0 {} (infer_type_subst [] (type_name_subst tenv.t t))`
        by metis_tac [infer_type_subst_empty_check] >>
      metis_tac [t_walkstar_no_vars,
        check_freevars_empty_convert_unconvert_id_replay])
  >- (`type_name_subst tenv.t t = probe_convert_t (t_walkstar s t')`
         by (* This is the previous goal *)
            (drule (hd (CONJUNCTS infer_p_wfs)) >>
             disch_then drule >>
             rw [] >>
             drule t_unify_apply >>
             disch_then drule >>
             rw [] >>
             drule t_unify_wfs >>
             disch_then drule >>
             rw [] >>
             drule sub_completion_apply_replay >>
             rpt (disch_then drule) >>
             rw [] >>
             drule check_freevars_type_name_subst >>
             rpt (disch_then drule) >>
             disch_then(qspec_then`0n` assume_tac)>>
             rw [] >>
             drule (hd (CONJUNCTS infer_type_subst_nil_replay)) >>
             rw [] >> fs [] >>
             `check_t 0 {} (infer_type_subst [] (type_name_subst tenv.t t))`
               by metis_tac [infer_type_subst_empty_check] >>
             metis_tac [t_walkstar_no_vars,
               check_freevars_empty_convert_unconvert_id_replay]) >>
      rw [GSYM probe_convert_env_def] >>
      first_x_assum irule >> rw [] >>
      imp_res_tac sub_completion_unify2_replay >>
      metis_tac [APPEND_ASSOC, APPEND, sub_completion_add_constraints_replay])
  >- (`?t env. v' = (t,env)` by (PairCases_on `v'` >> metis_tac []) >>
      `?ts' env'. v'' = (ts',env')` by (PairCases_on `v''` >> metis_tac []) >>
      rw [] >>
      `t_wfs st''.subst` by metis_tac [infer_p_wfs] >>
      `?ts. sub_completion tvs st''.next_uvar st''.subst ts s`
        by metis_tac [sub_completion_infer_p_replay] >>
      fs [probe_convert_env_def] >>
      metis_tac []));
val _ = show "infer_p_sound_typed" infer_p_sound_replay;
val _ = show "infer_e_sound_typed" (DB.fetch "infer_eSound" "infer_e_sound");
