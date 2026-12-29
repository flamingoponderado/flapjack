(* Typed capture for the completeness theorem in pegCompleteScript.sml.  The
   proof theory pegCompleteTheory is not built in the probe tree, so the
   statement is replayed verbatim with Parse.Term against cmlPEGTheory; the
   only pegComplete constant it names is `stoppers`, introduced with its
   source type. *)
load "preamble";
load "cmlPEGTheory";
load "NTpropertiesTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory NTpropertiesTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = new_theory "pegCompleteCompletenessProbe";
val _ = new_constant("stoppers", “:MMLnonT -> token -> bool”);

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* capture "completeness_typed" "completeness" *)
val _ = show_term "completeness_typed"
  (Parse.Term `∀pt N pfx sfx.
    valid_lptree cmlG pt ∧ ptree_head pt = NT (mkNT N) ∧
    mkNT N ∈ FDOM cmlPEG.rules ∧
    (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
    real_fringe pt = MAP (TOK ## I) pfx
    ⇒
    ∃eo.
      peg_eval cmlPEG (pfx ++ sfx, nt (mkNT N) I) (Success sfx [pt] eo)`);

(* capture "cmlG_unambiguous_typed" "cmlG_unambiguous" *)
val _ = show_term "cmlG_unambiguous_typed"
  (Parse.Term `valid_lptree cmlG pt1 ∧ ptree_head pt1 = NT (mkNT N) ∧
    valid_lptree cmlG pt2 ∧ ptree_head pt2 = NT (mkNT N) ∧
    mkNT N ∈ FDOM cmlPEG.rules ∧
    real_fringe pt2 = real_fringe pt1 ∧
    (∀s. s ∈ set (ptree_fringe pt1) ⇒ ∃t. s = TOK t) ⇒
      pt1 = pt2`);
