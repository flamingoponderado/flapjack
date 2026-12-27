(* Typed source declarations for typeSound (misc/typeSound cluster). *)
load "preamble";
load "typeSoundTheory";
open HolKernel Parse boolLib bossLib;
open preamble typeSoundTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="typeSound",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitThy label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by typeSound")
  | SOME (th,_) => show label th;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = emit "list_rel_flat_typed" "list_rel_flat";
val _ = emit "disjoint_image_typed" "disjoint_image";
val _ = emit "v_unchanged_typed" "v_unchanged";
(* Literal source replay of typeSoundScript.sml:411-419, including the
   SIMP_RULE post-processing of the Q.prove expression. *)
val type_v_exn = SIMP_RULE (srw_ss()) [] (Q.prove (
  `!tvs cenv senv.
      ctMap_has_exns cenv ==>
    type_v tvs cenv senv (Conv (SOME chr_stamp) []) Texn /\
    type_v tvs cenv senv (Conv (SOME subscript_stamp) []) Texn /\
    type_v tvs cenv senv (Conv (SOME bind_stamp) []) Texn /\
    type_v tvs cenv senv (Conv (SOME div_stamp) []) Texn`,
  ONCE_REWRITE_TAC [typeSoundInvariantsTheory.type_v_cases] >>
  srw_tac[][typeSoundInvariantsTheory.ctMap_has_exns_def] >>
  metis_tac [typeSoundInvariantsTheory.type_v_rules]));
val _ = show "type_v_exn_typed" type_v_exn;
val _ = emit "check_dup_ctors_thm_typed" "check_dup_ctors_thm";
val _ = emit "do_eq_Boolv_typed" "do_eq_Boolv";
val _ = emit "same_ctor_and_same_tid_typed" "same_ctor_and_same_tid";
val _ = emit "type_v_list_to_v_typed" "type_v_list_to_v";
val _ = emit "type_v_list_to_v_APPEND_typed" "type_v_list_to_v_APPEND";
val _ = emit "prim_canonical_values_thm_typed" "prim_canonical_values_thm";
val _ = emit "store_type_extension_def_typed" "store_type_extension_def";
val _ = emit "store_type_extension_refl_typed" "store_type_extension_refl";
val _ = emit "store_type_extension_weakS_typed" "store_type_extension_weakS";
val _ = emit "store_type_extension_trans_typed" "store_type_extension_trans";
val _ = emitThy "weakS_def_typed" "weakening" "weakS_def";
val _ = emitThy "weakS_refl_typed" "weakening" "weakS_refl";
val _ = emitThy "weakS_bind_typed" "weakening" "weakS_bind";
val _ = emitThy "weak_tenvE_def_typed" "weakening" "weak_tenvE_def";
val _ = emitThy "weak_tenvE_refl_typed" "weakening" "weak_tenvE_refl";
val _ = emit "type_all_env_extend_typed" "type_all_env_extend";
val _ = emit "ctor_canonical_values_thm_typed" "ctor_canonical_values_thm";
val _ = emit "store_assign_type_sound_typed" "store_assign_type_sound";
(* Literal source replay of typeSoundScript.sml:138-149 (`has_lists_v_to_list` is
   [local], so it is not exported by typeSoundTheory; the replay records the exact
   source typing under show_types, with `v` free as in the source). *)
val _ = (print "has_lists_v_to_list_typed=";
  print_term (Parse.Term `
    !ctMap tvs tenvS t3.
      ctMap_ok ctMap /\
      ctMap_has_lists ctMap /\
      type_v tvs ctMap tenvS v (Tlist t3)
      ==>
      ?vs. v_to_list v = SOME vs /\
           EVERY (\v. type_v tvs ctMap tenvS v t3) vs /\
           (t3 = Tchar ==> ?vs. v_to_char_list v = SOME vs) /\
           (t3 = Tstring ==> ?str. vs_to_string vs = SOME str)`);
  print "\n");

val _ = emit "prim_canonical_Boolv_thm_typed" "prim_canonical_Boolv_thm";
(* Literal source replay of typeSoundScript.sml:681-688 (`prim_canonical_Boolv_cases`
   is [local]; the replay records the exact source typing under show_types). *)
val _ = (print "prim_canonical_Boolv_cases_typed=";
  print_term (Parse.Term `
    type_v tvs ctMap tenvS v (Tapp [] Tbool_num) /\
    ctMap_ok ctMap /\
    ctMap_has_bools ctMap
    ==>
    v = Boolv T \/ v = Boolv F`);
  print "\n");

(* Literal source replays of typeSoundScript.sml:232, :59, :422 and :332; these
   theorems are [local], so the replays record their exact source typing. *)
val _ = (print "same_type_refl_typed=";
  print_term (Parse.Term `!t. same_type t t`); print "\n");
val _ = (print "sing_list_typed=";
  print_term (Parse.Term `!l. LENGTH l = 1 <=> ?x. l = [x]`); print "\n");
val _ = (print "EVERY_LIST_REL_typed=";
  print_term (Parse.Term `!n ctMap tenvS t vs.
    EVERY (\v. type_v n ctMap tenvS v t) vs =
    LIST_REL (type_v n ctMap tenvS) vs (REPLICATE (LENGTH vs) t)`); print "\n");
val _ = (print "type_v_Boolv_typed=";
  print_term (Parse.Term `ctMap_has_bools ctMap ==> type_v tvs ctMap tenvS (Boolv b) Tbool`);
  print "\n");
val _ = (print "type_funs_fst_typed=";
  print_term (Parse.Term
    `!tenv tenvE funs tenv'. type_funs tenv tenvE funs tenv' ==> MAP FST funs = MAP FST tenv'`);
  print "\n");

(* Literal source replays of typeSoundScript.sml:2052 and :2043 ([local]). *)
val _ = (print "check_ctor_tenv_dups_typed=";
  print_term (Parse.Term `!tenvT tds. check_ctor_tenv tenvT tds ==> EVERY check_dup_ctors tds`);
  print "\n");
val _ = (print "type_sound_invariant_union_typed=";
  print_term (Parse.Term
    `type_sound_invariant st env ctMap tenvS (tids1 ∪ tids2) tenv
       ==> type_sound_invariant st env ctMap tenvS tids1 tenv`);
  print "\n");

(* Literal source replay of typeSoundScript.sml:314 (`type_env_conv_thm` is [local]). *)
val _ = (print "type_env_conv_thm_typed=";
  print_term (Parse.Term `
    !ctMap envC tenvC.
      nsAll2 (type_ctor ctMap) envC tenvC ==>
      !cn tvs ts tn ti.
        (nsLookup tenvC cn = SOME (tvs,ts,ti) ==>
         ?cn' stamp.
           nsLookup envC cn = SOME (LENGTH ts,stamp) /\
           FLOOKUP ctMap stamp = SOME (tvs, ts, ti)) /\
        (nsLookup tenvC cn = NONE ==> nsLookup envC cn = NONE)`);
  print "\n");

(* Literal source replays of typeSoundScript.sml:346 and :395 ([local]). *)
val _ = (print "type_recfun_env_help_typed=";
  print_term (Parse.Term `
    !fn funs funs' ctMap tenv bindings tenvE env tenvS tvs bindings'.
      ALL_DISTINCT (MAP FST funs') /\
      tenv_ok tenv /\
      type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) /\
      tenv_val_exp_ok tenvE /\
      num_tvs tenvE = 0 /\
      (!fn t. (ALOOKUP bindings fn = SOME t) ==> (ALOOKUP bindings' fn = SOME t)) /\
      type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs' bindings' /\
      type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bindings
      ==>
      LIST_REL (\ (x,y) (x',y'). x = x' /\ (\ (tvs,t). type_v tvs ctMap tenvS y t) y')
               (MAP (\ (fn,n,e). (fn,Recclosure env funs' fn)) funs)
               (MAP (\ (x,t). (x,tvs,t)) bindings)`);
  print "\n");
val _ = (print "type_recfun_env_typed=";
  print_term (Parse.Term `
    !funs ctMap tenvS tvs tenv tenvE env bindings.
      tenv_ok tenv /\
      type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) /\
      tenv_val_exp_ok tenvE /\
      num_tvs tenvE = 0 /\
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings /\
      ALL_DISTINCT (MAP FST funs)
      ==>
      LIST_REL (\ (x,y) (x',y'). x = x' /\ (\ (tvs,t). type_v tvs ctMap tenvS y t) y')
               (MAP (\ (fn,n,e). (fn,Recclosure env funs fn)) funs)
               (MAP (\ (x,t). (x,tvs,t)) bindings)`);
  print "\n");

(* Literal source replays of weakeningScript.sml:80, 90, 101, 110, 124, 146 and 158. *)
val _ = (print "weak_tenvE_freevars_typed=";
  print_term (Parse.Term `
    !tenv tenv' tvs t.
      weak_tenvE tenv' tenv /\
      check_freevars (num_tvs tenv) tvs t
      ==>
      check_freevars (num_tvs tenv') tvs t`); print "\n");
val _ = (print "weak_tenvE_bind_typed=";
  print_term (Parse.Term `
    !tenv tenv' n tvs t.
      weak_tenvE tenv' tenv ==>
      weak_tenvE (Bind_name n tvs t tenv') (Bind_name n tvs t tenv)`); print "\n");
val _ = (print "weak_tenvE_opt_bind_typed=";
  print_term (Parse.Term `
    !tenv tenv' n tvs t.
      weak_tenvE tenv' tenv ==>
      weak_tenvE (opt_bind_name n tvs t tenv') (opt_bind_name n tvs t tenv)`); print "\n");
val _ = (print "weak_tenvE_bind_tvar_typed=";
  print_term (Parse.Term `
    !tenv tenv' tvs.
      weak_tenvE tenv' tenv ==>
      weak_tenvE (bind_tvar tvs tenv') (bind_tvar tvs tenv)`); print "\n");
val _ = (print "weak_tenvE_bind_var_list_typed=";
  print_term (Parse.Term `
    !bindings tenvE tenvE' n tvs t.
      weak_tenvE tenvE' tenvE ==>
      weak_tenvE (bind_var_list tvs bindings tenvE') (bind_var_list tvs bindings tenvE)`);
  print "\n");
val _ = (print "eLookupC_weak_typed=";
  print_term (Parse.Term `
    !cn tenv tenv' tvs ts tn.
      weak_tenv tenv' tenv /\
      nsLookup tenv.c cn = SOME (tvs,ts,tn)
      ==>
      nsLookup tenv'.c cn = SOME (tvs,ts,tn)`); print "\n");
val _ = (print "eLookupV_weak_typed=";
  print_term (Parse.Term `
    !n tenv tenv' tvs t.
      weak_tenv tenv' tenv /\
      nsLookup tenv.v n = SOME (tvs,t)
      ==>
      ?tvs' t'. nsLookup tenv'.v n = SOME (tvs',t') /\ tscheme_inst (tvs,t) (tvs',t')`);
  print "\n");

(* Literal source replay of weakeningScript.sml:39. *)
val _ = (print "weak_tenv_refl_typed=";
  print_term (Parse.Term `
    !tenv. tenv_val_ok tenv.v ==> weak_tenv tenv tenv`); print "\n");

(* Literal source replays of weakeningScript.sml:333-372. *)
val _ = (print "weakCT_def_typed=";
  print_term (Parse.Term `
    !cenv_impl cenv_spec. weakCT cenv_impl cenv_spec <=> cenv_spec SUBMAP cenv_impl`); print "\n");
val _ = (print "weak_ctMap_lookup_typed=";
  print_term (Parse.Term `
    !ctMap ctMap' tvs ts stamp.
      weakCT ctMap' ctMap /\
      FLOOKUP ctMap stamp = SOME (tvs,ts)
      ==>
      FLOOKUP ctMap' stamp = SOME (tvs,ts)`); print "\n");
val _ = (print "weakCT_refl_typed=";
  print_term (Parse.Term `!ctMap. weakCT ctMap ctMap`); print "\n");
val _ = (print "weakCT_trans_typed=";
  print_term (Parse.Term `
    !C1 C2 C3. weakCT C1 C2 /\ weakCT C2 C3 ==> weakCT C1 C3`); print "\n");
val _ = (print "disjoint_env_weakCT_typed=";
  print_term (Parse.Term `
    !ctMap ctMap'.
      DISJOINT (FDOM ctMap') (FDOM ctMap)
      ==>
      weakCT (FUNION ctMap' ctMap) ctMap`); print "\n");
val _ = (print "weakCT2_typed=";
  print_term (Parse.Term `!ctMap ctMap'. weakCT (FUNION ctMap' ctMap) ctMap'`); print "\n");

(* Literal source replays of weakeningScript.sml:327, 378 and 396. *)
val _ = (print "gt_0_typed=";
  print_term (Parse.Term `!x:num. x >= 0`); print "\n");
val _ = (print "type_tenv_ctor_weakening_typed=";
  print_term (Parse.Term `
    !ctMap tenvC envC ctMap'.
      weakCT ctMap' ctMap /\
      nsAll2 (type_ctor ctMap) envC tenvC
      ==>
      nsAll2 (type_ctor ctMap') envC tenvC`); print "\n");
val _ = (print "type_tenv_val_weakening_lemma_typed=";
  print_term (Parse.Term `
    !ctMap tenvS tenvV envV ctMap' tenvS'.
      weakCT ctMap' ctMap /\
      weakS tenvS' tenvS /\
      nsAll2 (\i v (tvs,t).
              !tvs' ctMap' tenvS'.
                (tvs = 0 \/ tvs = tvs') /\
                weakCT ctMap' ctMap /\
                weakS tenvS' tenvS
                ==>
                type_v tvs' ctMap' tenvS' v t)
             envV tenvV
      ==>
      nsAll2 (\i v (tvs,t). type_v tvs ctMap' tenvS' v t) envV tenvV`); print "\n");

(* Literal source replays of weakeningScript.sml:203, 657 and 666. *)
val _ = (print "weak_def_typed=";
  print_term (Parse.Term `
    !tenv' tenv. weak tenv' tenv <=> tenv'.t = tenv.t /\ weak_tenv tenv' tenv`); print "\n");
val _ = (print "weak_tenv_extend_dec_tenv_typed=";
  print_term (Parse.Term `
    !tenv1 tenv2 tenv3.
      tenv_val_ok tenv1.v /\
      weak_tenv tenv2 tenv3
      ==>
      weak_tenv (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3)`); print "\n");
val _ = (print "weak_extend_dec_tenv_typed=";
  print_term (Parse.Term `
    !tenv1 tenv2 tenv3.
      tenv_ok tenv1 /\
      weak tenv2 tenv3
      ==>
      weak (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3)`); print "\n");

(* Literal source replay of weakeningScript.sml:208. *)
val _ = (print "type_p_weakening_typed=";
  print_term (Parse.Term `
    (!(tvs:num) (tenv:type_env) (p:pat) (t:t) (bindings:(mlstring # t) list).
       type_p tvs tenv p t bindings ==>
       !(tenv':type_env) (tvs':num). tvs' >= tvs /\ weak tenv' tenv ==>
         type_p tvs' tenv' p t bindings) /\
    (!(tvs:num) (tenv:type_env) (ps:pat list) (ts:t list)
       (bindings:(mlstring # t) list).
       type_ps tvs tenv ps ts bindings ==>
       !(tenv':type_env) (tvs':num). tvs' >= tvs /\ weak tenv' tenv ==>
         type_ps tvs' tenv' ps ts bindings)`); print "\n");

(* Literal source replay of weakeningScript.sml:316. *)
val _ = (print "type_e_weakening_typed=";
  print_term (Parse.Term `
    (!(tenv:type_env) (tenvE:tenv_val_exp) (e:exp) (t:t)
       (tenv':type_env) (tenvE':tenv_val_exp).
       type_e tenv tenvE e t /\ weak tenv' tenv /\ weak_tenvE tenvE' tenvE ==>
       type_e tenv' tenvE' e t) /\
    (!(tenv:type_env) (tenvE:tenv_val_exp) (es:exp list) (ts:t list)
       (tenv':type_env) (tenvE':tenv_val_exp).
       type_es tenv tenvE es ts /\ weak tenv' tenv /\ weak_tenvE tenvE' tenvE ==>
       type_es tenv' tenvE' es ts) /\
    (!(tenv:type_env) (tenvE:tenv_val_exp)
       (funs:(mlstring # mlstring # exp) list) (bindings:(mlstring # t) list)
       (tenv':type_env) (tenvE':tenv_val_exp).
       type_funs tenv tenvE funs bindings /\ weak tenv' tenv /\ weak_tenvE tenvE' tenvE ==>
       type_funs tenv' tenvE' funs bindings)`); print "\n");

(* Literal source replay of weakeningScript.sml:431. *)
val _ = (print "type_v_weakening_typed=";
  print_term (Parse.Term `
    (!(tvs:num) (ctMap:stamp |-> mlstring list # t list # num) (tenvS:num |-> store_t)
       (v:v) (t:t).
       type_v tvs ctMap tenvS v t ==>
       !(tvs':num) (ctMap':stamp |-> mlstring list # t list # num) (tenvS':num |-> store_t).
         ((tvs = (0:num)) \/ (tvs = tvs')) /\ weakCT ctMap' ctMap /\ weakS tenvS' tenvS ==>
         type_v tvs' ctMap' tenvS' v t)`); print "\n");

(* Literal source replays of weakeningScript.sml:549, 566 and 525. *)
val _ = (print "type_sv_weakening_typed=";
  print_term (Parse.Term `
    (!(ctMap:stamp |-> mlstring list # t list # num) (tenvS:num |-> store_t) (st:store_t)
       (sv:v store_v) (ctMap':stamp |-> mlstring list # t list # num) (tenvS':num |-> store_t).
       type_sv ctMap tenvS sv st /\ weakCT ctMap' ctMap /\ weakS tenvS' tenvS ==>
       type_sv ctMap' tenvS' sv st)`); print "\n");
val _ = (print "type_s_weakening_typed=";
  print_term (Parse.Term `
    (!(ctMap:stamp |-> mlstring list # t list # num) (tenvS:v store_v list)
       (st:num |-> store_t) (ctMap':stamp |-> mlstring list # t list # num).
       type_s ctMap tenvS st /\ weakCT ctMap' ctMap ==>
       type_s ctMap' tenvS st)`); print "\n");
val _ = (print "type_all_env_weakening_typed=";
  print_term (Parse.Term `
    (!(ctMap:stamp |-> mlstring list # t list # num) (tenvS:num |-> store_t)
       (tenv:type_env) (env:v sem_env) (ctMap':stamp |-> mlstring list # t list # num)
       (tenvS':num |-> store_t).
       weakCT ctMap' ctMap /\ weakS tenvS' tenvS /\ type_all_env ctMap tenvS env tenv ==>
       type_all_env ctMap' tenvS' env tenv)`); print "\n");

(* Literal source replay of weakeningScript.sml:672. *)
val _ = (print "type_d_weakening_typed=";
  print_term (Parse.Term `
    (!(check:bool) (tenv:type_env) (d:dec) (decls:num -> bool) (tenv':type_env).
       type_d check tenv d decls tenv' ==>
       !(tenv'':type_env). check = F /\ tenv_ok tenv'' /\ weak tenv'' tenv ==>
       type_d check tenv'' d decls tenv') /\
    (!(check:bool) (tenv:type_env) (d:dec list) (decls:num -> bool) (tenv':type_env).
       type_ds check tenv d decls tenv' ==>
       !(tenv'':type_env). check = F /\ tenv_ok tenv'' /\ weak tenv'' tenv ==>
       type_ds check tenv'' d decls tenv')`); print "\n");

(* Literal source replay of typeSoundScript.sml:576. *)
val _ = (print "store_alloc_type_sound_typed=";
  print_term (Parse.Term `
    (!(ctMap:stamp |-> mlstring list # t list # num) (tenvS:num |-> store_t)
       (store:v store_v list) (sv:v store_v) (st:store_t).
       ctMap_ok ctMap /\ type_s ctMap store tenvS /\ type_sv ctMap tenvS sv st ==>
       ?(store':v store_v list) (tenvS':num |-> store_t) (n:num).
         store_type_extension tenvS tenvS' /\
         store_alloc sv store = (store', n) /\
         type_s ctMap store' tenvS' /\
         FLOOKUP tenvS' n = SOME st)`); print "\n");

val _ = emit "opapp_type_sound_typed" "opapp_type_sound";

val _ = emit "build_conv_type_sound_typed" "build_conv_type_sound";

val _ = emit "EVERY_REPLICATE_typed" "EVERY_REPLICATE";

val _ = emit "op_type_sound_typed" "op_type_sound";
val _ = emit "pat_type_sound_typed" "pat_type_sound";
val _ = emit "lookup_var_sound_typed" "lookup_var_sound";
val _ = emit "exp_type_sound_typed" "exp_type_sound";
val _ = emit "type_e_con_check_typed" "type_e_con_check";
val _ = emit "decs_type_sound_no_check_typed" "decs_type_sound_no_check";
val _ = emit "decs_type_sound_typed" "decs_type_sound";
val _ = emit "semantics_type_sound_typed" "semantics_type_sound";

(* Local typeSound statements replayed verbatim from the source. *)
val _ = show_term "fst_triple_typed"
  (Parse.Term `(\ (x,y,z). x) = FST`);
val _ = show_term "eq_same_type_typed"
  (Parse.Term `
    (!v1 v2 tvs ctMap cns tenvS t.
       ctMap_ok ctMap ∧
       type_v tvs ctMap tenvS v1 t ∧
       type_v tvs ctMap tenvS v2 t
       ⇒
       do_eq v1 v2 ≠ Eq_type_error) ∧
    (!vs1 vs2 tvs ctMap cns tenvS ts.
       ctMap_ok ctMap ∧
       LIST_REL (type_v tvs ctMap tenvS) vs1 ts ∧
       LIST_REL (type_v tvs ctMap tenvS) vs2 ts
       ⇒
       do_eq_list vs1 vs2 ≠ Eq_type_error)`);
val _ = show_term "remove_lambda_prod_type_sound_typed"
  (Parse.Term `(\ (x,y). P x y) = (\xy. P (FST xy) (SND xy))`);
val _ = show_term "build_tdefs_build_tenv_typed"
  (Parse.Term `
    !tenvT (tds : type_def) (tids : type_ident list) next (ctMap : ctMap).
      EVERY (λ(_, _, ctors). ALL_DISTINCT (MAP FST ctors)) tds ∧
      LENGTH tds = LENGTH tids ⇒
      nsAll2
        (type_ctor (ctMap |++ REVERSE (type_def_to_ctMap tenvT next tds tids)))
        (build_tdefs next tds : env_ctor)
        (build_ctor_tenv tenvT tds tids)`);

(* Local weakening statements replayed verbatim from the source. *)
val _ = show_term "weak_tenvE_bind_tvar2_typed"
  (Parse.Term `
    !tenv tenv' n tvs t.
    tenv_val_exp_ok tenv ∧
    num_tvs tenv = 0 ∧
    weak_tenvE tenv' tenv ⇒
    weak_tenvE (bind_tvar tvs tenv') (bind_tvar 0 tenv)`);
val _ = show_term "type_e_weakening_lem_typed"
  (Parse.Term `
    (!tenv tenvE e t. type_e tenv tenvE e t ⇒
      ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_e tenv' tenvE' e t) ∧
   (!tenv tenvE es ts. type_es tenv tenvE es ts ⇒
      ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_es tenv' tenvE' es ts) ∧
   (!tenv tenvE funs bindings. type_funs tenv tenvE funs bindings ⇒
      ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_funs tenv' tenvE' funs bindings)`);
val _ = show_term "remove_lambda_prod_weakening_typed"
  (Parse.Term `(\(x,y). P x y) = (\xy. P (FST xy) (SND xy))`);
