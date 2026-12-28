(* Typed captures for the source-local Pattern_nV_nCons and
   Pattern_input_monotone0 statements.  The proof theory pegCompleteTheory is
   not built in the probe tree, so the statements are replayed verbatim with
   Parse.Term against cmlPEGTheory; the only pegComplete constant they name is
   `stoppers`, introduced with its source type. *)
load "preamble";
load "cmlPEGTheory";
load "NTpropertiesTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory NTpropertiesTheory;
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

(* capture "Pattern_input_monotone0_typed" "Pattern_input_monotone0" *)
val _ = show_term "Pattern_input_monotone0_typed"
  (Parse.Term `∀N i0 rlist b i r l sfx eo res.
    (N ∈ {nPbase; nPtuple; nPattern; nPapp; nPatternList; nPas; nPcons; nV} ∧ ¬b ∧
     (i ≠ [] ⇒ FST (HD i) ∈ stoppers N) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
     peg_eval cmlPEG (i0, nt (mkNT N) I) (Success i r eo) ⇒
     peg_eval cmlPEG (i0 ++ sfx, nt (mkNT N) I) (Success (i ++ sfx) r eo)) ∧
    (N = nPbase ∧ b ∧
     (i ≠ [] ⇒ FST (HD i) ∉ firstSet cmlG [NN nPbase]) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∉ firstSet cmlG [NN nPbase]) ∧
     peg_eval_list cmlPEG (i0, nt (mkNT N) I) (i, rlist, l, res) ⇒
     ∃res'.
       peg_eval_list cmlPEG (i0 ++ sfx, nt (mkNT N) I)
         (i ++ sfx, rlist, res'))`);

(* capture "Pattern_input_monotone_typed" "Pattern_input_monotone" *)
val pat0_monotone =
  Parse.Term `∀N i0 rlist b i r l sfx eo res.
    (N ∈ {nPbase; nPtuple; nPattern; nPapp; nPatternList; nPas; nPcons; nV} ∧ ¬b ∧
     (i ≠ [] ⇒ FST (HD i) ∈ stoppers N) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
     peg_eval cmlPEG (i0, nt (mkNT N) I) (Success i r eo) ⇒
     peg_eval cmlPEG (i0 ++ sfx, nt (mkNT N) I) (Success (i ++ sfx) r eo)) ∧
    (N = nPbase ∧ b ∧
     (i ≠ [] ⇒ FST (HD i) ∉ firstSet cmlG [NN nPbase]) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∉ firstSet cmlG [NN nPbase]) ∧
     peg_eval_list cmlPEG (i0, nt (mkNT N) I) (i, rlist, l, res) ⇒
     ∃res'.
       peg_eval_list cmlPEG (i0 ++ sfx, nt (mkNT N) I)
         (i ++ sfx, rlist, res'))`;
val _ = show_term "Pattern_input_monotone_typed"
  (concl (SIMP_RULE bool_ss [FORALL_AND_THM] (ASSUME pat0_monotone)));

(* capture "extend_Pbase_list_typed" "extend_Pbase_list" *)
val _ = show_term "extend_Pbase_list_typed"
  (Parse.Term `∀results pfx sfx sfx' result e eo.
    peg_eval_list cmlPEG (pfx, nt (mkNT nPbase) I) ([], results, e) ∧
    peg_eval cmlPEG (sfx, nt (mkNT nPbase) I) (Success sfx' result eo) ∧
    (sfx' ≠ [] ⇒ FST (HD sfx') ∉ firstSet cmlG [NN nPbase]) ⇒
    ∃e'. peg_eval_list cmlPEG (pfx ++ sfx, nt (mkNT nPbase) I)
      (sfx', results ++ [result], e')`);
