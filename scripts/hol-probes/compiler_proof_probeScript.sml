(* Typed statement capture for compilerProofScript.sml. *)
load "preamble";
load "semanticsTheory";
load "inferTheory";
load "inferPropsTheory";
load "envRelTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferTheory inferPropsTheory envRelTheory semanticsTheory
  typeSystemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_compiler_proof_probe";

val _ = print "infertype_prog_correct_typed=";
val _ = print_term (Parse.Term `
  !st ienv p.
  env_rel st.tenv ienv ∧
  st.type_ids = count start_type_id ∧
  inf_set_tids_ienv (count start_type_id) ienv ∧
  set_tids_tenv (count start_type_id) st.tenv
  ⇒
  ∃c' x. infertype_prog ienv p =
    if can_type_prog st p then M_success c' else M_failure x`);
val _ = print "\n";
