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

val _ = print "MAPI_thm_gen_typed=";
val _ = print_term (Parse.Term `∀f l x. MAPi (\a. f (a + x)) l = mapi f x l`);
val _ = print "\n";

val _ = print "partition_aux_thm_typed=";
val _ = print_term (Parse.Term `∀f l l1 l2.
    partition_aux f l l1 l2 =
    (REVERSE l1++(FILTER f l), REVERSE l2++(FILTER ($~ o f) l))`);
val _ = print "\n";

val _ = print "foldli_aux_thm_typed=";
val _ = print_term (Parse.Term `∀l f e n. foldli_aux f e n l =
    FOLDRi (\n'. f (LENGTH l + n - (SUC n'))) e (REVERSE l)`);
val _ = print "\n";
