(* Typed captures for the remaining named pegSoundScript declarations.  The
   proof theory pegSoundTheory is not built in the probe tree, so every
   statement is replayed with Parse.Term against cmlPEGTheory and pairTheory. *)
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

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = show_term "peg_eval_choicel_CONS_typed"
  (Parse.Term `!x. peg_eval (G :(α, β, γ list, δ) peg)
    ((i0 :(α # locs) list),
     (cmlPEG$choicel ((h :(α, β, γ list, δ) pegsym)::
                      (t :(α, β, γ list, δ) pegsym list))))
    (x :((α # locs) list, γ list, δ) pegresult) <=>
    (?i r eopt. peg_eval G (i0,h) (Success i r eopt) /\
                x = Success i r eopt) \/
    (?res2 fl1 fe1 i r eopt fl2 fe2.
      peg_eval G (i0,h) (Failure fl1 fe1) /\
      peg_eval G (i0, cmlPEG$choicel t) res2 /\
      (res2 = Success i r eopt /\
       x = Success i r (optmax MAXerr (SOME (fl1,fe1)) eopt) \/
       res2 = Failure fl2 fe2 /\
       x = UNCURRY Failure (MAXerr (fl1,fe1) (fl2,fe2))))`);

val _ = show_term "fadisj_eq_imp_typed"
  (Parse.Term `(((!(x :'a). (P :'a -> bool) x) \/ (Q :bool)) <=>
                  (!(x :'a). ~P x ==> Q)) /\
                (((Q :bool) \/ (!(x :'a). P x)) <=>
                  (!(x :'a). ~P x ==> Q))`);

val _ = show_term "PAIR_MAP_I_typed"
  (Parse.Term `((((f :'a -> 'b) ## (I :'c -> 'c)) (x :'a # 'c)) =
                  ((f (FST x) :'b), (SND x :'c))) <=> T`);

val _ = show_term "bindNT0_lemma_typed"
  (Parse.Term `bindNT0 (ntnm :MMLnonT)
      (l :(α, MMLnonT, locs) parsetree list) =
      mkNd (mkNT ntnm) l`);

val _ = show_term "pmap_EQ_pair_typed"
  (Parse.Term `(((f :'a -> 'b) ## (g :'c -> 'd)) (p :'a # 'c) =
                  (((a :'b), (b :'d)) :'b # 'd)) <=>
                (?c d. p = (c,d) /\ f c = a /\ g d = b)`);

val _ = show_term "pair_EQ_components_typed"
  (Parse.Term `((p :'a # 'b) = ((x :'a), SND p) <=> FST p = x) /\
                ((((x :'a), SND p) :'a # 'b) = p <=> FST p = x) /\
                (p = (FST p, (y :'b)) <=> SND p = y) /\
                ((((FST p), (y :'b)) :'a # 'b) = p <=> SND p = y)`);
