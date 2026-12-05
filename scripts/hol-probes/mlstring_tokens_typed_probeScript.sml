(* Typed replays of the `[local]` mlstring tokens/fields theorems at the pinned
   CakeML revision.  `[local]` theorems are not exported by the theory database,
   so each statement is parsed from its exact source text in mlstringTheory's
   scope with `show_types` on. *)
load "preamble";
load "mlstringTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlstringTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

val _ = print "tokens_aux_filter_typed=";
val _ = print_term (Parse.Term `!f s ss n len. (n + len = strlen s) ==>
    (concat (tokens_aux f s ss n len) =
      implode (REVERSE ss++FILTER ($~ o f) (DROP n (explode s))))`);
val _ = print "\n";

val _ = print "fields_aux_filter_typed=";
val _ = print_term (Parse.Term `!f s ss n len. (n + len = strlen s) ==>
    (concat (fields_aux f s ss n len) =
      implode (REVERSE ss++FILTER ($~ o f) (DROP n (explode s))))`);
val _ = print "\n";

val _ = print "fields_aux_length_typed=";
val _ = print_term (Parse.Term `!f s ss n len. (n + len = strlen s) ==>
    (LENGTH (fields_aux f s ss n len) =
      LENGTH (FILTER f (DROP n (explode s))) + 1)`);
val _ = print "\n";
