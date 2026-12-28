(* Typed captures for the remaining named pegSoundScript declarations.  The
   proof theory pegSoundTheory is not built in the probe tree, so every
   statement is replayed with Parse.Term against cmlPEGTheory and pairTheory.
   The terms are the HOL source text verbatim, without extra type ascriptions,
   so HOL infers the carrier types. *)
(* Capture registry for scripts/sweep-hol-signatures.py:
   capture "peg_eval_choicel_CONS_typed" "peg_eval_choicel_CONS"
   capture "fadisj_eq_imp_typed" "FADISJ_EQ_IMP'"
   capture "PAIR_MAP_I_typed" "PAIR_MAP_I"
   capture "bindNT0_lemma_typed" "bindNT0_lemma"
   capture "pmap_EQ_pair_typed" "pmap_EQ_pair"
   capture "pair_EQ_components_typed" "pair_EQ_components" *)
load "cmlPEGTheory";
load "pairTheory";
open HolKernel Parse boolLib bossLib;
open cmlPEGTheory pairTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = hide "choicel";
Overload choicel = “cmlPEG$choicel”;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = show_term "peg_eval_choicel_CONS_typed"
  (Parse.Term `∀x. peg_eval G (i0, choicel (h::t)) x ⇔
        (∃i r eopt.
           peg_eval G (i0, h) (Success i r eopt) ∧ x = Success i r eopt) ∨
        (∃res2 fl1 fe1 i r eopt fl2 fe2.
           peg_eval G (i0,h) (Failure fl1 fe1) ∧
           peg_eval G (i0,choicel t) res2 ∧
           (res2 = Success i r eopt ∧
            x = Success i r (optmax MAXerr (SOME (fl1,fe1)) eopt) ∨
            res2 = Failure fl2 fe2 ∧
            x = UNCURRY Failure (MAXerr (fl1, fe1) (fl2,fe2))))`);

val _ = show_term "fadisj_eq_imp_typed"
  (Parse.Term `((∀x. P x) ∨ Q ⇔ ∀x. ~P x ⇒ Q) ∧
                ((Q ∨ ∀x. P x) ⇔ ∀x. ~P x ⇒ Q)`);

val _ = show_term "PAIR_MAP_I_typed"
  (Parse.Term `(f ## I) x = (f (FST x), SND x) ⇔ T`);

val _ = show_term "bindNT0_lemma_typed"
  (concl (REWRITE_RULE [GSYM (DB.fetch "cmlPEG" "mkNd_def")]
     (DB.fetch "cmlPEG" "bindNT0_def")));

val _ = show_term "pmap_EQ_pair_typed"
  (Parse.Term `(f ## g) p = (a,b) ⇔ ∃c d. p = (c,d) ∧ f c = a ∧ g d = b`);

val _ = show_term "pair_EQ_components_typed"
  (Parse.Term `(p = (x,SND p) ⇔ FST p = x) ∧
                ((x,SND p) = p ⇔ FST p = x) ∧
                (p = (FST p,y) ⇔ SND p = y) ∧
                ((FST p,y) = p ⇔ SND p = y)`);
