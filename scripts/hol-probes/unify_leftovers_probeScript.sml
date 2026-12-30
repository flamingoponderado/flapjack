(* Typed captures for the remaining unifyScript declarations needed by the
   inference proof scripts. Loads the built unifyTheory. *)
load "unifyTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "capply_subst_thm_typed" unifyTheory.capply_subst_thm;
val _ = emit "cunifyl_NIL2_typed" unifyTheory.cunifyl_NIL2;
val _ = emit "cunifyl_NILCONS_typed" unifyTheory.cunifyl_NILCONS;
val _ = emit "cunifyl_CONS2_typed" unifyTheory.cunifyl_CONS2;
val _ = emit "cunifyl_CONSNIL_typed" unifyTheory.cunifyl_CONSNIL;
val _ = emit "sunify_wf_typed" unifyTheory.sunify_wf;
val _ = emit "sunify_t_elim_typed" unifyTheory.sunify_t_elim;
val _ = emit "substR_unify_typed" unifyTheory.substR_unify;
val _ = emit "t_ext_s_check_eqn_typed" unifyTheory.t_ext_s_check_eqn;
val _ = emit "ts_unify_def_typed" unifyTheory.ts_unify_def;
val _ = emit "t_unify_eqn_typed" unifyTheory.t_unify_eqn;
val _ = emit "apply_subst_t_eqn_typed" unifyTheory.apply_subst_t_eqn;
val _ = emit "t_unify_strongind_typed" unifyTheory.t_unify_strongind;
val _ = emit "t_unify_apply_typed" unifyTheory.t_unify_apply;
val _ = emit "t_unify_apply2_typed" unifyTheory.t_unify_apply2;
val _ = emit "t_rangevars_def_typed" unifyTheory.t_rangevars_def;
val _ = emit "finite_t_rangevars_typed" unifyTheory.finite_t_rangevars;
val _ = emit "no_vars_lem_typed" unifyTheory.no_vars_lem;
val _ = emit "no_vars_extend_subst_vwalk_typed" unifyTheory.no_vars_extend_subst_vwalk;
val _ = emit "no_vars_extend_subst_typed" unifyTheory.no_vars_extend_subst;
val _ = emit "eqs_t_unify_typed" unifyTheory.eqs_t_unify;
val _ = emit "t_compat_eqs_t_unify_typed" unifyTheory.t_compat_eqs_t_unify;
