load "balanced_mapTheory";
load "ternaryComparisonsTheory";
open HolKernel Parse Tactic Rewrite simpLib boolLib bossLib Tactical BasicProvers comparisonTheory pred_setTheory finite_mapTheory arithmeticTheory balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported_ternary label name =
  case DB.lookup {Thy="ternaryComparisons",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

fun emit_exported_comparison label name =
  case DB.lookup {Thy="comparison",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

fun emit_exported_bm label name =
  case DB.lookup {Thy="balanced_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported_ternary "option_compare_def_typed" "option_compare_def";
val _ = emit_exported_comparison "option_cmp2_def_typed" "option_cmp2_def";
val _ = emit_exported_bm "restrict_set_def_typed" "restrict_set_def";
val _ = emit_exported_bm "restrict_domain_def_typed" "restrict_domain_def";
val _ = emit_exported_bm "bounded_root_def_typed" "bounded_root_def";

val key_ordered_to_fmap = Tactical.prove (``!cmp k t res.
  good_cmp cmp ==> (key_ordered cmp k t res <=>
    !ks. ks IN FDOM (to_fmap cmp t) ==> key_set_cmp cmp k ks res)``,
  Tactical.THEN (Induct_on `t`,
    Tactical.THEN (rw [key_ordered_def,to_fmap_def],
      Tactical.THEN (Tactic.EQ_TAC,
        Tactical.THEN (rw [], metis_tac [key_set_cmp_thm])))));
val FLOOKUP_EXT' = FLOOKUP_EXT |> SIMP_RULE (srw_ss()) [FUN_EQ_THM];

val trim_thm_replay = prove (``!t lk hk cmp.
  good_cmp cmp /\ invariant cmp t
  ==>
  invariant cmp (trim cmp lk hk t) /\
  bounded_root cmp lk hk (trim cmp lk hk t) /\
  to_fmap cmp (trim cmp lk hk t) SUBMAP to_fmap cmp t /\
  restrict_domain cmp lk hk (to_fmap cmp (trim cmp lk hk t)) =
     restrict_domain cmp lk hk (to_fmap cmp t)``,
 Cases_on `lk` >>
 Cases_on `hk` >>
 simp [bounded_root_def, trim_def, restrict_set_def, option_cmp_def,
       option_cmp2_def] >>
 Induct_on `t` >>
 simp [trim_help_lesser_def, trim_help_greater_def, trim_help_middle_def,
       key_ordered_def] >>
 fs [invariant_eq] >>
 rpt gen_tac >>
 strip_tac >>
 rpt $ qpat_x_assum ‘∀x._’ $ drule_then strip_assume_tac >>
 gs [] >>
 IF_CASES_TAC >> fs [] >>
 every_case_tac >>
 simp [to_fmap_def] >>
 fs [SUBMAP_DEF, restrict_domain_def, DRESTRICTED_FUNION, DRESTRICT_FUPDATE] >>
 rw [invariant_def] >>
 rw [FAPPLY_FUPDATE_THM, FUNION_DEF, FLOOKUP_EXT', FLOOKUP_DRESTRICT,
     FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
 rw [] >>
 every_case_tac >>
 fs [flookup_thm, key_ordered_to_fmap, restrict_set_def, option_cmp_def,
     option_cmp2_def] >>
 rfs [key_ordered_to_fmap] >>
 metis_tac [cmp_thms, key_set_eq, key_set_cmp_thm, to_fmap_key_set]);
val _ = if null(hyp trim_thm_replay) then () else raise Fail "open trim_thm hypotheses";
val _ = emit "trim_thm_typed" trim_thm_replay;
