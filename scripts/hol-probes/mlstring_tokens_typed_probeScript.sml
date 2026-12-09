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

val _ = print "TOKENS_eq_tokens_aux_typed=";
val _ = print_term (Parse.Term `!P ls ss n len. (n + len = LENGTH (explode ls)) ==>
    (MAP explode (tokens_aux P ls ss n len) =
      case ss of
        | (h::t) => if (len <> 0) /\ ($~ (P (EL n (explode ls)))) then
            (REVERSE (h::t) ++ HD (TOKENS P (DROP n (explode ls))))::TL (TOKENS P (DROP n (explode ls)))
          else if (len <> 0) then
            REVERSE (h::t)::(TOKENS P (DROP n (explode ls)))
          else [REVERSE (h::t)]
        | [] => (TOKENS P (DROP n (explode ls))))`);
val _ = print "\n";

val _ = print "TOKENS_eq_tokens_typed=";
val _ = print_term (Parse.Term `!P ls. (MAP explode (tokens P ls) = TOKENS P (explode ls))`);
val _ = print "\n";

val _ = print "TOKENS_eq_tokens_sym_typed=";
val _ = print_term (Parse.Term `!P ls. tokens P ls = MAP implode (TOKENS P (explode ls))`);
val _ = print "\n";

val _ = print "tokens_append_typed=";
val _ = print_term (Parse.Term `!P s1 x s2. P x ==>
    (tokens P (strcat (strcat s1 (toString x)) s2) = tokens P s1 ++ tokens P s2)`);
val _ = print "\n";
