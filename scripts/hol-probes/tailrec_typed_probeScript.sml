(* Typed captures for the tailrecScript.sml rows used by the bignum proof.
   The theory is built in the pinned HOL installation under
   examples/machine-code/hoare-triple; all declarations are exported and read
   from the theory DB. *)
val _ = loadPath :=
  (Globals.HOLDIR ^ "/examples/machine-code/hoare-triple") :: !loadPath;
load "tailrecTheory";
open HolKernel Parse boolLib bossLib;
open tailrecTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="tailrec",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "TAILREC_PRE_def_typed" "TAILREC_PRE_def";
val _ = emit_exported "TAILREC_def_typed" "TAILREC_def";
val _ = emit_exported "SHORT_TAILREC_def_typed" "SHORT_TAILREC_def";
val _ = emit_exported "SHORT_TAILREC_PRE_def_typed" "SHORT_TAILREC_PRE_def";
val _ = emit_exported "TAILREC_PRE_THM_typed" "TAILREC_PRE_THM";
val _ = emit_exported "TAILREC_PRE_INDUCT_typed" "TAILREC_PRE_INDUCT";
val _ = emit_exported "TAILREC_THM_typed" "TAILREC_THM";
val _ = emit_exported "TAILREC_PRE_IMP_typed" "TAILREC_PRE_IMP";
val _ = emit_exported "TAILREC_EQ_THM_typed" "TAILREC_EQ_THM";
val _ = emit_exported "SHORT_TAILREC_THM_typed" "SHORT_TAILREC_THM";
val _ = emit_exported "SHORT_TAILREC_PRE_INDUCT_typed" "SHORT_TAILREC_PRE_INDUCT";
val _ = emit_exported "SHORT_TAILREC_SIM_typed" "SHORT_TAILREC_SIM";
