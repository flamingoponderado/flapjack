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

val _ = print "generalise_no_uvars_typed=";
val _ = print_term (Parse.Term `
  (!t m n s dbvars.
    check_t dbvars {} t ⇒
    generalise m n s t = (0, s, t)) ∧
  (!ts m n s dbvars.
    EVERY (check_t dbvars {}) ts ⇒
    generalise_list m n s ts = (0, s, ts))`);
val _ = print "\n";
