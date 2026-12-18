(* Typed replays of the `[local]` mllist theorems at the pinned CakeML
   revision.  `[local]` theorems are not exported by the theory database, so
   each statement is parsed from its exact source text in mllistTheory's scope
   with `show_types` on. *)
load "preamble";
load "mllistTheory";
open HolKernel Parse boolLib bossLib;
open preamble mllistTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show_term label name tm = (print (label ^ "="); print_term tm; print "\n");

val _ = print "MAPI_thm_gen_typed=";
val _ = print_term (Parse.Term `∀f l x. MAPi (\a. f (a + x)) l = mapi f x l`);
val _ = print "\n";

val _ = print "partition_aux_thm_typed=";
val _ = print_term (Parse.Term `∀f l l1 l2.
    partition_aux f l l1 l2 =
    (REVERSE l1++(FILTER f l), REVERSE l2++(FILTER ($~ o f) l))`);
val _ = print "\n";

val _ = show_term "foldli_aux_thm_typed" "foldli_aux_thm"
  (Parse.Term `∀l f e n. foldli_aux f e n l =
    FOLDRi (\n'. f (LENGTH l + n - (SUC n'))) e (REVERSE l)`);

(* Literal source replays of mllistScript.sml:591, :621 and :655; those three
   theorems are [local], so the theory DB does not export them.  The second
   argument records the HOL name for the signature sweep. *)
val _ = show_term "map_rev_lemma_typed" "map_rev'_lemma"
  (Parse.Term `!f xs acc. map_rev' f xs acc = map_rev' f xs [] ++ acc`);
val _ = show_term "filter_rev_lemma_typed" "filter_rev'_lemma"
  (Parse.Term `!P xs acc. filter_rev' P xs acc = filter_rev' P xs [] ++ acc`);
val _ = show_term "flat_rev_lemma_typed" "flat_rev'_lemma"
  (Parse.Term `!l acc. flat_rev' l acc = flat_rev' l [] ++ acc`);
