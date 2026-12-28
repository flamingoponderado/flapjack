(* Typed capture for the source-local Pattern_nV_nCons statement.  The proof
   theory pegCompleteTheory is not built in the probe tree, so the statement is
   replayed verbatim with Parse.Term against cmlPEGTheory; the only pegComplete
   constant it names is `stoppers`, introduced with its source type. *)
load "preamble";
load "cmlPEGTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = new_theory "pegCompletePatternProbe";
val _ = new_constant("stoppers", “:MMLnonT -> token -> bool”);

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* capture "Pattern_nV_nCons_typed" "Pattern_nV_nCons" *)
val _ = show_term "Pattern_nV_nCons_typed"
  (Parse.Term `peg_eval cmlPEG (i, nt (mkNT nV) I) (Success j r eo) ∧
      (j ≠ [] ⇒ FST (HD j) ∈ stoppers nPcons) ⇒
      ∃r1 eo1. peg_eval cmlPEG (i, nt (mkNT nPcons) I) (Success j r1 eo1)`);
