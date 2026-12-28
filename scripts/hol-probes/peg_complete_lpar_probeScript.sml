(* Typed capture for the local peg_eval_TyOp_LparT statement.  The proof
   theory pegCompleteTheory is not built in the probe tree, so the statement
   is replayed with Parse.Term against cmlPEGTheory, verbatim from the HOL
   source without extra type ascriptions. *)
load "cmlPEGTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* capture "peg_eval_TyOp_LparT_typed" "peg_eval_TyOp_LparT" *)
val _ = show_term "peg_eval_TyOp_LparT_typed"
  (Parse.Term `peg_eval cmlPEG ((LparT, loc)::i0, nt (mkNT nTyOp) I)
                 (Success i r eo) ⇔ F`);
