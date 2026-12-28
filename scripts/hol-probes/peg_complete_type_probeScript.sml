(* Typed capture for the Type_input_monotone statement.  The proof theory
   pegCompleteTheory is not built in the probe tree, so the statement is
   replayed verbatim with Parse.Term against cmlPEGTheory; the only pegComplete
   constant it names is `stoppers`, introduced with its source type. *)
load "preamble";
load "cmlPEGTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = new_theory "pegCompleteTypeProbe";
val _ = new_constant("stoppers", “:MMLnonT -> token -> bool”);

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* capture "Type_input_monotone_typed" "Type_input_monotone" *)
val _ = show_term "Type_input_monotone_typed"
  (Parse.Term `∀ (N :MMLnonT) (i0 :(token # locs) list) (i :(token # locs) list)
      (r :(token, MMLnonT, locs) parsetree list) (sfx :(token # locs) list)
      (eo :(locs # string) option).
     N ∈ {nTypeList2; nTypeList1; nType; nPType; nDType; nTbase} ∧
     (i ≠ [] ⇒ FST (HD i) ∈ stoppers N) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
     peg_eval cmlPEG (i0, nt (mkNT N) I) (Success i r eo) ⇒
     peg_eval cmlPEG (i0 ++ sfx, nt (mkNT N) I) (Success (i ++ sfx) r eo)`);
