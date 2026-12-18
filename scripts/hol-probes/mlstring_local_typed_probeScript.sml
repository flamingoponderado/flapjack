(* Typed replays of the `[local]` mlstring `collate_aux` theorems at the pinned
   CakeML revision.  `[local]` theorems are not exported by the theory
   database, so each statement is parsed from its exact source text in
   mlstringTheory's scope with `show_types` on. *)
load "preamble";
load "mlstringTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlstringTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show_term label name tm = (print (label ^ "="); print_term tm; print "\n");

(* The three collate_aux statements are also replayed by the mlvector probe
   under the same labels; registering the HOL name here lets the signature
   sweep pair each replay with its own source file. *)
val _ = show_term "collate_aux_less_thm_typed" "collate_aux_less_thm"
  (Parse.Term `!f s1 s2 n len.
    n + len = strlen s1 /\ strlen s1 < strlen s2 ==>
    collate_aux f s1 s2 Less n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2))`);
val _ = show_term "collate_aux_equal_thm_typed" "collate_aux_equal_thm"
  (Parse.Term `!f s1 s2 n len.
    n + len = strlen s2 /\ strlen s1 = strlen s2 ==>
    collate_aux f s1 s2 Equal n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2))`);
val _ = show_term "collate_aux_greater_thm_typed" "collate_aux_greater_thm"
  (Parse.Term `!f s1 s2 n len.
    n + len = strlen s2 /\ strlen s2 < strlen s1 ==>
    collate_aux f s1 s2 Greater n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2))`);

val _ = print "compare_aux_equal_typed=";
val _ = print_term (Parse.Term `!s1 s2 ord_in start len.
    (compare_aux s1 s2 ord_in start len = EQUAL) ==> (ord_in = EQUAL)`);
val _ = print "\n";

val _ = print "translate_aux_thm_typed=";
val _ = print_term (Parse.Term `!f s n len.
    (n + len = strlen s) ==> (translate_aux f s n len = MAP f (DROP n (explode s)))`);
val _ = print "\n";

val _ = print "transitive_mlstring_lt_typed=";
val _ = print_term (Parse.Term `transitive mlstring_lt`);
val _ = print "\n";

val _ = print "irreflexive_mlstring_lt_typed=";
val _ = print_term (Parse.Term `irreflexive mlstring_lt`);
val _ = print "\n";

val _ = print "trichotomous_mlstring_lt_typed=";
val _ = print_term (Parse.Term `trichotomous mlstring_lt`);
val _ = print "\n";

val _ = print "take_prefix_typed=";
val _ = print_term (Parse.Term `!l s. TAKE l s ≼ s`);
val _ = print "\n";

val _ = print "string_lt_remove_take_typed=";
val _ = print_term (Parse.Term `!s1 s2 x. TAKE x s1 < TAKE x s2 ==> s1 < s2`);
val _ = print "\n";

val _ = print "string_lt_take_mono_typed=";
val _ = print_term (Parse.Term `!s1 s2 x. s1 < s2 ==> TAKE x s1 < TAKE x s2 \/ (TAKE x s1 = TAKE x s2)`);
val _ = print "\n";

val _ = print "string_prefix_le_typed=";
val _ = print_term (Parse.Term `!s1 s2. s1 ≼ s2 ==> s1 <= s2`);
val _ = print "\n";

val _ = print "compare_aux_spec_typed=";
val _ = print_term (Parse.Term `!s1 s2 ord_in start len.
    len + start ≤ strlen s1 /\ len + start ≤ strlen s2 ==>
    (compare_aux s1 s2 ord_in start len =
      if TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2)) then
        ord_in
      else if string_lt (TAKE len (DROP start (explode s1))) (TAKE len (DROP start (explode s2))) then
        LESS
      else
        GREATER)`);
val _ = print "\n";

val _ = print "compare_aux_refl_typed=";
val _ = print_term (Parse.Term `!s1 s2 start len.
    start + len ≤ strlen s1 /\ start + len ≤ strlen s2
    ==>
    ((compare_aux s1 s2 EQUAL start len = EQUAL)
     ⇔
     (TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2))))`);
val _ = print "\n";

val _ = print "compare_aux_sym_typed=";
val _ = print_term (Parse.Term `!s1 s2 ord_in start len ord_out.
    (compare_aux s1 s2 ord_in start len = ord_out)
    ⇔
    (compare_aux s2 s1 (flip_ord ord_in) start len = flip_ord ord_out)`);
val _ = print "\n";

val _ = print "isprefix_thm_aux_typed=";
val _ = print_term (Parse.Term `!ys xs zs.
    LENGTH ys <= LENGTH zs ==>
    (isStringThere_aux (strlit (xs ++ ys)) (strlit (xs ++ zs))
       (LENGTH xs) (LENGTH xs) (LENGTH ys) ⇔
       ys ≼ zs)`);
val _ = print "\n";
