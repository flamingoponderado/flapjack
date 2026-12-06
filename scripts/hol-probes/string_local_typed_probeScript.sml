(* Typed replays of the `[local]` SPLITP/TAIL lemmas re-proved inside
   `HOL/src/string/stringScript.sml`.  `[local]` theorems are not exported by
   the theory database, so each statement is parsed from its exact source text
   in stringTheory's scope with `show_types` on.  Only HOL core theories are
   loaded, so the CakeML `preamble` is not needed. *)
load "listTheory";
load "rich_listTheory";
load "stringTheory";
open HolKernel Parse boolLib bossLib;
open listTheory rich_listTheory stringTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val _ = print "SPLITP_MONO_typed=";
val _ = print_term (Parse.Term `!P l. LENGTH (SND (SPLITP P l)) <= LENGTH l`);
val _ = print "\n";

val _ = print "TAIL_MONO_typed=";
val _ = print_term (Parse.Term `!l. ~(l = []) ==> LENGTH (TL l) < LENGTH l`);
val _ = print "\n";

val _ = show "STRCAT_EQ_EMPTY_typed" stringTheory.STRCAT_EQ_EMPTY;

val _ = show "UNIV_IMAGE_CHR_count_256_typed" stringTheory.UNIV_IMAGE_CHR_count_256;
val _ = show "FINITE_UNIV_char_typed" stringTheory.FINITE_UNIV_char;
