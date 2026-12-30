(* Typed replay captures of the envRel soundness and approximation theorems. *)
load "inferPropsTheory";
load "namespacePropsTheory";
load "primTypesTheory";
load "typeSysPropsTheory";
load "semanticPrimitivesTheory";
load "preamble";
open HolKernel Parse boolLib bossLib;
open preamble inferPropsTheory inferTheory typeSystemTheory primTypesTheory
  semanticPrimitivesTheory unifyTheory typeSysPropsTheory namespacePropsTheory;
val _ = new_theory "flapjack_env_rel_sound_replay";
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

val probe_tscheme_approx_def = Define `
  probe_tscheme_approx max_tvs s (tvs,t) (tvs',t') ⇔
    ∃subst'. LENGTH subst' = tvs' ∧
      EVERY (check_t (max_tvs + tvs) (FDOM s)) subst' ∧
      ∀subst. LENGTH subst = tvs ⇒
        t_walkstar s (infer_deBruijn_subst subst t) =
        t_walkstar s (infer_deBruijn_subst (MAP (infer_deBruijn_subst subst) subst') t')`;

val probe_env_rel_sound_def = Define `
  probe_env_rel_sound s ienv tenv tenvE ⇔
    ienv.inf_t = tenv.t ∧ ienv.inf_c = tenv.c ∧
    ∀x ts. nsLookup ienv.inf_v x = SOME ts ⇒
      ∃tvs' t'. check_freevars (tvs' + num_tvs tenvE) [] t' ∧
        lookup_var x tenvE tenv = SOME (tvs', t') ∧
        probe_tscheme_approx (num_tvs tenvE) s ts (tvs', unconvert_t t')`;

val check_t_to_check_freevars_replay = Q.prove(
  `!tvs (n:num set) t. check_t tvs {} t ⇒ check_freevars tvs [] (probe_convert_t t)`,
  ho_match_mp_tac check_t_ind >>
  rw [check_t_def, check_freevars_def, probe_convert_t_def, EVERY_MAP] >>
  fs [EVERY_MEM]);

val check_t_empty_unconvert_convert_id_replay = Q.prove(
  `!t n. check_t n {} t ⇒ unconvert_t (probe_convert_t t) = t`,
  ho_match_mp_tac (fetch "-" "probe_convert_t_ind") >>
  rw [] >> fs [unconvert_t_def, probe_convert_t_def, check_t_def] >>
  fs [MAP_MAP_o, MAP_EQ_ID, EVERY_MEM] >> metis_tac []);

val tscheme_approx_refl_replay = Q.prove(
  `!max_tvs s tvs t. probe_tscheme_approx max_tvs s (tvs,t) (tvs,t)`,
  rw [probe_tscheme_approx_def] >>
  qexists_tac `MAP Infer_Tvar_db (COUNT_LIST tvs)` >>
  rw [LENGTH_COUNT_LIST, EVERY_MAP, every_count_list, check_t_def,
      MAP_MAP_o, combinTheory.o_DEF, infer_deBruijn_subst_alt] >>
  irule (METIS_PROVE [] ``y = y' ⇒ f x y = f x y'``) >>
  irule (METIS_PROVE [] ``y = y' ⇒ f y x = f y' x``) >>
  irule LIST_EQ >> rw [LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]);
val _ = show "tscheme_approx_refl_typed" tscheme_approx_refl_replay;

val tscheme_approx_trans_replay = Q.prove(
  `probe_tscheme_approx max_tvs s (tvs1,t1) (tvs2,t2) ∧
   probe_tscheme_approx 0 s (tvs2,t2) (tvs3,t3) ⇒
   probe_tscheme_approx max_tvs s (tvs1,t1) (tvs3,t3)`,
  rw [probe_tscheme_approx_def] >>
  qexists_tac `MAP (infer_deBruijn_subst subst') subst''` >>
  simp [] >>
  conj_asm1_tac >-
    (fs [EVERY_MAP, EVERY_MEM] >> rw [] >>
     irule check_t_infer_deBruijn_subst >> rw [EVERY_MEM] >>
     first_x_assum drule >> metis_tac [check_t_more2, ADD_ASSOC, ADD_COMM]) >>
  rw [MAP_MAP_o] >> AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  irule (GSYM (CONJUNCT2 infer_deBruijn_subst_twice)) >>
  qexists_tac `FDOM s` >> metis_tac [check_t_more2, ADD_COMM, ADD_ASSOC]);
val _ = show "tscheme_approx_trans_typed" tscheme_approx_trans_replay;

val tscheme_approx_thm_replay = Q.prove(
  `!t' max_tvs s tvs tvs' t.
    t_wfs s ⇒
    (probe_tscheme_approx max_tvs s (tvs,t) (tvs',t') ⇒
     !subst.
      LENGTH subst = tvs ∧
      EVERY (check_t max_tvs {}) subst
      ⇒
      ?subst'.
        LENGTH subst' = tvs' ∧
        EVERY (check_t max_tvs (FDOM s)) subst' ∧
        t_walkstar s (infer_deBruijn_subst subst t) =
        t_walkstar s (infer_deBruijn_subst subst' t'))`,
  rw [probe_tscheme_approx_def] >>
  qexists_tac `MAP (infer_deBruijn_subst subst) subst'` >>
  fs [EVERY_MAP, EVERY_MEM] >>
  rw [] >>
  first_x_assum drule >>
  rw [] >>
  irule check_t_infer_deBruijn_subst >>
  metis_tac [EVERY_MEM, check_t_more5, SUBSET_DEF, NOT_IN_EMPTY]);
val _ = show "tscheme_approx_thm_typed" tscheme_approx_thm_replay;

val tscheme_approx_weakening_replay = Q.prove(
  `!tvs tvs' s1 s2 ts1 ts2.
    probe_tscheme_approx tvs s1 ts1 ts2 ∧
    t_wfs s2 ∧
    s1 SUBMAP s2 ∧
    tvs ≤ tvs'
    ⇒
    probe_tscheme_approx tvs' s2 ts1 ts2`,
  rw [] >>
  Cases_on `ts1` >>
  Cases_on `ts2` >>
  fs [probe_tscheme_approx_def] >>
  rw [] >>
  qexists_tac `subst'` >>
  rw [] >>
  `tvs + (tvs' - tvs) = tvs'` by decide_tac >-
    prove_tac [SUBMAP_DEF, check_t_more5, SUBSET_DEF, check_t_more2, ADD_COMM, ADD_ASSOC] >>
  first_x_assum (qspec_then `subst` mp_tac) >>
  rw [] >>
  metis_tac [t_walkstar_idempotent, t_walkstar_SUBMAP]);
val _ = show "tscheme_approx_weakening_typed" tscheme_approx_weakening_replay;

val tscheme_approx0_replay = Q.prove(
  `!tvs s t. t_wfs s ⇒ probe_tscheme_approx tvs s (0, t) (0, t_walkstar s t)`,
  rw [probe_tscheme_approx_def, LENGTH_NIL, infer_deBruijn_subst_id, t_walkstar_idempotent]);
val _ = show "tscheme_approx0_typed" tscheme_approx0_replay;

val env_rel_sound_lookup_none_replay = Q.prove(
  `!ienv tenv s tenvE id.
    probe_env_rel_sound s ienv tenv tenvE ∧
    lookup_var id tenvE tenv = NONE
    ⇒
    nsLookup ienv.inf_v id = NONE`,
  rw [probe_env_rel_sound_def, lookup_var_def] >>
  every_case_tac >>
  fs [] >>
  CCONTR_TAC >>
  `?v. nsLookup ienv.inf_v id = SOME v` by metis_tac [option_nchotomy] >>
  fs [] >>
  first_x_assum drule >>
  strip_tac >>
  every_case_tac >>
  fs []);
val _ = show "env_rel_sound_lookup_none_typed" env_rel_sound_lookup_none_replay;

val env_rel_sound_lookup_some_replay = Q.prove(
  `!id ts s ienv tenv tenvE.
    nsLookup ienv.inf_v id = SOME ts ∧ probe_env_rel_sound s ienv tenv tenvE
    ⇒
    ?tvs' t'.
      check_freevars (tvs' + num_tvs tenvE) [] t' ∧
      lookup_var id tenvE tenv = SOME (tvs',t') ∧
      probe_tscheme_approx (num_tvs tenvE) s ts (tvs', unconvert_t t')`,
  rw [probe_env_rel_sound_def]);
val _ = show "env_rel_sound_lookup_some_typed" env_rel_sound_lookup_some_replay;

val env_rel_sound_extend_tvs_replay = Q.prove(
  `!s ienv tenv bindings tvs.
    t_wfs s ∧
    probe_env_rel_sound s ienv tenv Empty
    ⇒
    probe_env_rel_sound s ienv tenv (bind_tvar tvs Empty)`,
  rw [probe_env_rel_sound_def] >>
  first_x_assum drule >>
  simp [bind_tvar_def, lookup_var_def, lookup_varE_def, tveLookup_def] >>
  rw [] >>
  every_case_tac >>
  fs [] >>
  rw []
  >- metis_tac [check_freevars_add, DECIDE ``x+y>=x:num``, ADD_COMM, ADD_ASSOC]
  >- metis_tac [SUBMAP_REFL, tscheme_approx_weakening_replay, DECIDE ``0n ≤ x``]
  >- metis_tac [check_freevars_add, DECIDE ``x+y>=x:num``, ADD_COMM, ADD_ASSOC]
  >- metis_tac [SUBMAP_REFL, tscheme_approx_weakening_replay, DECIDE ``0n ≤ x``]);
val _ = show "env_rel_sound_extend_tvs_typed" env_rel_sound_extend_tvs_replay;

val env_rel_sound_extend0_replay = Q.prove(
  `!s x t ienv tenv tenvE.
    probe_env_rel_sound s ienv tenv tenvE ∧
    t_wfs s ∧
    check_t (num_tvs tenvE) (FDOM s) t ∧
    (!uv. uv ∈ FDOM s ⇒ check_t (num_tvs tenvE) {} (t_walkstar s (Infer_Tuvar uv)))
    ⇒
    probe_env_rel_sound s (ienv with inf_v := nsBind x (0,t) ienv.inf_v)
      tenv (Bind_name x 0 (probe_convert_t (t_walkstar s t)) tenvE)`,
  rw [probe_env_rel_sound_def] >>
  Cases_on `Short x = x'` >>
  rw [] >>
  simp [lookup_var_def, lookup_varE_def, tveLookup_def, deBruijn_inc0] >-
    (`check_t (num_tvs tenvE) {} (t_walkstar s t)`
       by (irule (CONJUNCT1 check_t_walkstar) >> simp []) >>
     drule check_t_empty_unconvert_convert_id_replay >>
     rw [check_t_to_check_freevars_replay] >>
     fs [] >>
     rw [] >>
     metis_tac [tscheme_approx0_replay]) >-
    (fs [] >>
     first_x_assum drule >>
     rw [] >>
     every_case_tac >>
     fs [lookup_var_def, lookup_varE_def]));
val _ = show "env_rel_sound_extend0_typed" env_rel_sound_extend0_replay;

val probe_env_rel_complete_def = Define `
  probe_env_rel_complete s ienv tenv tenvE ⇔
    ienv.inf_t = tenv.t ∧ ienv.inf_c = tenv.c ∧
    ∀x tvs t. lookup_var x tenvE tenv = SOME (tvs, t) ⇒
      (∃n. check_freevars n [] t) ∧
      ∃tvs' t'. nsLookup ienv.inf_v x = SOME (tvs',t') ∧
        probe_tscheme_approx (num_tvs tenvE) s (tvs,unconvert_t t) (tvs',t')`;

val probe_convert_env_def = Define `
  probe_convert_env s env =
    MAP (\(x,t). (x, probe_convert_t (t_walkstar s t))) env`;

val env_rel_complete_lookup_none_replay = Q.prove(
  `!ienv tenv s tenvE x.
    probe_env_rel_complete s ienv tenv tenvE ∧
    nsLookup ienv.inf_v x = NONE
    ⇒
    nsLookup tenv.v x = NONE`,
  rw [probe_env_rel_complete_def, lookup_var_def] >>
  first_x_assum (qspec_then `x` mp_tac) >>
  simp [lookup_varE_def] >>
  every_case_tac >>
  rw [] >>
  metis_tac [option_nchotomy, pair_CASES]);
val _ = show "env_rel_complete_lookup_none_typed" env_rel_complete_lookup_none_replay;

val env_rel_sound_merge0_replay = Q.prove(
  `!s ienv bindings tenv tenvE.
    t_wfs s ∧
    (!uv. uv ∈ FDOM s ⇒ check_t (num_tvs tenvE) {} (t_walkstar s (Infer_Tuvar uv))) ∧
    EVERY (\(x,t). check_t 0 (FDOM s) t) bindings ∧
    probe_env_rel_sound s ienv tenv tenvE
    ⇒
    probe_env_rel_sound s
      (ienv with inf_v := nsAppend (alist_to_ns (MAP (\(n,t). (n,0,t)) bindings)) ienv.inf_v)
      tenv
      (bind_var_list 0 (probe_convert_env s bindings) tenvE)`,
  rw [probe_env_rel_sound_def] >>
  fs [nsLookup_nsAppend_some, nsLookup_alist_to_ns_some, nsLookup_alist_to_ns_none] >-
    (rw [lookup_var_def, lookup_varE_def, tveLookup_bvl, probe_convert_env_def, deBruijn_inc0] >>
     fs [ALOOKUP_MAP] >>
     rw [] >-
       (irule check_t_to_check_freevars_replay >>
        irule (CONJUNCT1 check_t_walkstar) >>
        rw [] >>
        fs [EVERY_MEM] >>
        imp_res_tac ALOOKUP_MEM >>
        first_x_assum drule >>
        fs [] >>
        metis_tac [check_t_more2, DECIDE ``x + 0n = x``]) >-
       (`check_t (num_tvs tenvE) {} (t_walkstar s t)`
          by (irule (CONJUNCT1 check_t_walkstar) >>
              simp [] >>
              imp_res_tac ALOOKUP_MEM >>
              fs [EVERY_MEM] >>
              first_x_assum drule >>
              rw [] >>
              metis_tac [check_t_more2, DECIDE ``z + 0n = z``]) >>
        drule check_t_empty_unconvert_convert_id_replay >>
        simp [] >>
        disch_then kall_tac >>
        irule tscheme_approx0_replay >>
        rw [])) >-
    (first_x_assum drule >>
     rw [lookup_var_def, lookup_varE_def] >>
     CASE_TAC >>
     fs [tveLookup_bvl] >>
     every_case_tac >>
     fs [deBruijn_inc0, ALOOKUP_MAP, probe_convert_env_def] >>
     fs []));
val _ = show "env_rel_sound_merge0_typed" env_rel_sound_merge0_replay;

val env_rel_e_sound_letrec_merge0_replay = Q.prove(
  `!funs ienv tenv tenvE s uvs.
    t_wfs s ∧
    (!uv. uv ∈ FDOM s ⇒ check_t (num_tvs tenvE) {} (t_walkstar s (Infer_Tuvar uv))) ∧
    count (uvs + LENGTH funs) ⊆ FDOM s ∧
    probe_env_rel_sound s ienv tenv tenvE
    ⇒
    probe_env_rel_sound s
      (ienv with inf_v :=
        nsAppend
          (alist_to_ns
            (MAP2 (\(f,x,e) uvar. (f,0,uvar))
              funs
              (MAP (\n. Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH funs)))))
          ienv.inf_v)
      tenv
      (bind_var_list 0 (MAP2 (\(f,x,e) t. (f,t))
                         funs
                         (MAP (\n. probe_convert_t (t_walkstar s (Infer_Tuvar (uvs + n))))
                           (COUNT_LIST (LENGTH funs)))) tenvE)`,
  induct_on `funs` >>
  srw_tac[] [COUNT_LIST_def, bind_var_list_def] >>
  PairCases_on `h` >>
  srw_tac[] [bind_var_list_def] >>
  last_x_assum drule >>
  disch_then drule >>
  full_simp_tac (bool_ss) [DECIDE ``x+SUC y=SUC x + y``] >>
  disch_then drule >>
  disch_then drule >>
  rw [] >>
  drule env_rel_sound_extend0_replay >>
  simp [MAP_MAP_o, combinTheory.o_DEF] >>
  disch_then (qspecl_then [`h0`, `Infer_Tuvar uvs`] mp_tac) >>
  simp [check_t_def] >>
  fs [SUBSET_DEF] >>
  simp_tac (srw_ss()++ARITH_ss) [ADD1] >>
  rw [] >>
  ONCE_REWRITE_TAC [DECIDE ``n + (x + 1) = x + (n + 1n)``] >>
  metis_tac []);
val _ = show "env_rel_e_sound_letrec_merge0_typed" env_rel_e_sound_letrec_merge0_replay;

val env_rel_e_sound_empty_to_replay = Q.prove(
  `!s ienv tenv tenvE.
    t_wfs s ∧ ienv_ok {} ienv ∧ probe_env_rel_sound FEMPTY ienv tenv tenvE
    ⇒
    probe_env_rel_sound s ienv tenv tenvE`,
  rw [probe_env_rel_sound_def] >>
  first_x_assum drule >>
  rw [] >>
  rename1 `lookup_var _ _ _ = SOME (tvs', t')` >>
  qexists_tac `tvs'` >>
  qexists_tac `t'` >>
  simp [] >>
  irule tscheme_approx_weakening_replay >>
  simp [] >>
  qexists_tac `FEMPTY` >>
  simp [SUBMAP_FEMPTY] >>
  HINT_EXISTS_TAC >> fs []);
val _ = show "env_rel_e_sound_empty_to_typed" env_rel_e_sound_empty_to_replay;
