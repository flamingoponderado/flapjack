(* Typed capture for crepLangScript.sml `MEM_IMP_exp_size`: a member of an
   expression list is smaller than the list's generated size. *)
load "preamble";
load "crepLangTheory";
open HolKernel Parse boolLib bossLib preamble crepLangTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "crepLang", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in crepLang>\n");

val _ = emit "MEM_IMP_exp_size_typed" "MEM_IMP_exp_size";
