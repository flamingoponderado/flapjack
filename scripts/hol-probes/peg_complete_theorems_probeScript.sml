(* Typed captures for the source-local completeness helper statements in
   pegCompleteScript.sml.  The proof theory pegCompleteTheory is not built in
   the probe tree, so the statements are replayed verbatim with Parse.Term
   against cmlPEGTheory; the only pegComplete constant they name is `stoppers`,
   introduced with its source type. *)
load "preamble";
load "cmlPEGTheory";
load "NTpropertiesTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory NTpropertiesTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = new_theory "pegCompleteTheoremsProbe";
val _ = new_constant("stoppers", “:MMLnonT -> token -> bool”);

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* capture "eapp_complete_typed" "eapp_complete" *)
val _ = show_term "eapp_complete_typed"
  (Parse.Term `(∀pt' pfx' sfx' N.
       LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
       mkNT N ∈ FDOM cmlPEG.rules ∧
       ptree_head pt' = NN N ∧ real_fringe pt' = MAP (TK ## I) pfx' ∧
       (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers N) ⇒
       ∃eo.
         peg_eval cmlPEG (pfx' ++ sfx', nt(mkNT N)I) (Success sfx' [pt'] eo)) ∧
    (∀pt' sfx'.
       valid_lptree cmlG pt' ∧ ptree_head pt' = NN nEbase ∧
       real_fringe pt' = MAP (TK ## I) master ∧
       (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers nEbase) ⇒
       ∃eo.
       peg_eval cmlPEG (master ++ sfx', nt (mkNT nEbase) I)
                (Success sfx' [pt'] eo))
    ⇒
     ∀pfx apt sfx.
       IS_SUFFIX master pfx ∧ valid_lptree cmlG apt ∧
       ptree_head apt = NN nEapp ∧ real_fringe apt = MAP (TK ## I) pfx ∧
       (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nEapp) ⇒
       ∃eo.
         peg_eval cmlPEG (pfx ++ sfx, nt (mkNT nEapp) I) (Success sfx [apt] eo)`);

(* capture "papp_complete_typed" "papp_complete" *)
val _ = show_term "papp_complete_typed"
  (Parse.Term `(∀pt' pfx' N sfx'.
     LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
     mkNT N ∈ FDOM cmlPEG.rules ∧ ptree_head pt' = NN N ∧
     real_fringe pt' = MAP (TK ## I) pfx' ∧
     (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers N) ⇒
     ∃eo.
       peg_eval cmlPEG (pfx' ++ sfx', nt (mkNT N) I) (Success sfx' [pt'] eo)) ∧
  (∀pt' sfx'.
     valid_lptree cmlG pt' ∧ ptree_head pt' = NN nConstructorName ∧
     real_fringe pt' = MAP (TK ## I) master ⇒
     ∃eo.
       peg_eval cmlPEG (master ++ sfx', nt (mkNT nConstructorName) I)
                (Success sfx' [pt'] eo)) ⇒
  ∀pfx accpt sfx.
    pfx <<= master ∧
    valid_lptree cmlG accpt ∧ ptree_head accpt = NN nPConApp ∧
    real_fringe accpt = MAP (TK ## I) pfx ∧
    (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nPConApp) ⇒
    ∃cpt i bpts eo e.
       peg_eval cmlPEG
                (pfx ++ sfx, nt (mkNT nConstructorName) I)
                (Success i [cpt] eo) ∧
       peg_eval_list cmlPEG (i, nt (mkNT nPbase) I) (sfx, bpts, e) ∧
       accpt =
       FOLDL (λpcpt bpt. bindNT0 nPConApp [pcpt; bpt])
             (mkNd (mkNT nPConApp) [cpt]) (FLAT bpts)`);

(* capture "dtype_complete_typed" "dtype_complete" *)
val _ = show_term "dtype_complete_typed"
  (Parse.Term `(∀pt' pfx' sfx' N.
     LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
     mkNT N ∈ FDOM cmlPEG.rules ∧
     ptree_head pt' = NN N ∧ real_fringe pt' = MAP (TK ## I) pfx' ∧
     (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers N) ⇒
     ∃eo.
       peg_eval cmlPEG (pfx' ++ sfx', nt (mkNT N) I) (Success sfx' [pt'] eo)) ∧
  (∀pt' sfx'.
     valid_lptree cmlG pt' ∧ ptree_head pt' = NN nTbase ∧
     real_fringe pt' = MAP (TK ## I) master ∧
     (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers nEbase) ⇒
     ∃eo.
       peg_eval cmlPEG (master ++ sfx',nt (mkNT nTbase) I)
                (Success sfx' [pt'] eo))
  ⇒
  ∀pfx apt sfx.
    IS_SUFFIX master pfx ∧ valid_lptree cmlG apt ∧
    ptree_head apt = NN nDType ∧ real_fringe apt = MAP (TK ## I) pfx ∧
    (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nDType) ⇒
    ∃eo.
      peg_eval cmlPEG (pfx ++ sfx, nt (mkNT nDType) I) (Success sfx [apt] eo)`);

(* capture "peg_linfix_complete_typed" "peg_linfix_complete" *)
val _ = show_term "peg_linfix_complete_typed"
  (Parse.Term `(∀n. SEP = NT n ⇒
       ∃nn. n = mkNT nn ∧ nt (mkNT nn) I ∈ Gexprs cmlPEG ∧
            stoppers nn = UNIV) ∧
  (∀n. C = NT n ⇒ ∃nn. n = mkNT nn) ∧
  (∀t. t ∈ firstSet cmlG [SEP] ⇒ t ∉ stoppers P) ∧
  (∀n. C = NT (mkNT n) ⇒
       (∀t. t ∈ firstSet cmlG [SEP] ⇒ t ∈ stoppers n) ∧
       (∀t. t ∈ stoppers P ⇒ t ∈ stoppers n)) ∧
  ¬peg0 cmlPEG (sym2peg C) ∧ ¬nullable cmlG [C] ∧
  ¬peg0 cmlPEG (sym2peg SEP) ∧ ¬nullable cmlG [SEP] ∧
  cmlG.rules ' (mkNT P) = { [NT (mkNT P); SEP; C] ; [C] } ∧
  (∀pt pfx0 sfx.
     LENGTH pfx0 < LENGTH master ∧
     (∀n. ptree_head pt = NT (mkNT n) ∧ sfx ≠ [] ⇒
          FST (HD sfx) ∈ stoppers n) ∧
     valid_lptree cmlG pt ∧ ptree_head pt ∈ {SEP; C} ∧
     real_fringe pt = MAP (TOK ## I) pfx0 ⇒
     ∃eo.
       peg_eval cmlPEG (pfx0 ++ sfx, sym2peg (ptree_head pt))
                (Success sfx [pt] eo)) ∧
  (∀pt sfx.
     valid_lptree cmlG pt ∧ ptree_head pt = C ∧
     (∀n. C = NT (mkNT n) ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers n) ∧
     real_fringe pt = MAP (TOK ## I) master ⇒
     ∃eo.
       peg_eval cmlPEG (master ++ sfx, sym2peg C) (Success sfx [pt] eo))
 ⇒
 ∀pfx pt sfx.
   IS_SUFFIX master pfx ∧
   valid_lptree cmlG pt ∧ ptree_head pt = NT (mkNT P) ∧
   (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers P) ∧
   real_fringe pt = MAP (TOK ## I) pfx
  ⇒
  ∃eo.
    peg_eval cmlPEG (pfx ++ sfx,
                     peg_linfix (mkNT P) (sym2peg C) (sym2peg SEP))
             (Success sfx [pt] eo)`);
