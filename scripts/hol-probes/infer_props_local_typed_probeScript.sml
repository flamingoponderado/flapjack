(* Typed replays of the `[local]` inferProps theorems at the pinned CakeML
   revision.  `[local]` theorems are not exported by the theory database, so
   each statement is parsed from its exact source text in inferPropsTheory's
   scope with `show_types` on. *)
load "preamble";
load "inferPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

val _ = print "eta2_thm_typed=";
val _ = print_term (Parse.Term `(\x. f a b x) = f a b`);
val _ = print "\n";

val _ = print "count_list_one_typed=";
val _ = print_term (Parse.Term `COUNT_LIST 1 = [0]`);
val _ = print "\n";

(* `nub_eq_nil` is exported by inferPropsTheory (it is not `[local]`), so the
   statement is fetched from the theory database rather than replayed. *)
val _ = print "nub_eq_nil_typed=";
val _ = print_term (concl (DB.fetch "inferProps" "nub_eq_nil"));
val _ = print "\n";
