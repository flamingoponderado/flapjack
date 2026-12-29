(* Typed captures for parserProofScript.sml's parser correctness statements.
   The proof theory parserProofTheory is not built in the probe tree, so the
   statements are replayed verbatim with Parse.Term against the
   cmlParseTheory and semanticsTheory definitions they name. *)
load "preamble";
load "cmlParseTheory";
load "semanticsTheory";
open HolKernel Parse boolLib bossLib;
open cmlParseTheory semanticsTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = new_theory "parserProofProbe";

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* capture "parse_prog_correct0_typed" "parse_prog_correct0" *)
val _ = show_term "parse_prog_correct0_typed"
  (Parse.Term `(parse_prog s = Failure fl fe ⇒ parse s = NONE) ∧
    (parse_prog s = Success s' a eo ⇒ parse s = SOME a ∧ s' = [])`);

(* capture "parse_prog_correct_typed" "parse_prog_correct" *)
val _ = show_term "parse_prog_correct_typed"
  (Parse.Term `(parse s = NONE ⇔ ∃fl fe. parse_prog s = Failure fl fe) ∧
    (parse s = SOME a ⇔ ∃eo. parse_prog s = Success [] a eo)`);
