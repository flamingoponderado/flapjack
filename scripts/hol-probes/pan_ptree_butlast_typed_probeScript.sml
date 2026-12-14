(* Typed captures for the butlast fragment of
   cakeml/pancake/parser/panPtreeConversionScript.sml. *)
load "panPtreeConversionTheory";
open HolKernel Parse boolLib bossLib panPtreeConversionTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "panPtreeConversion", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in panPtreeConversion>\n");

val _ = emit "panPtreeConversion_butlast_def_typed" "butlast_def";
val _ = emit "panPtreeConversion_butlast_length_typed" "butlast_length";
val _ = emit "panPtreeConversion_butlast_tl_typed" "butlast_tl";
val _ = emit "panPtreeConversion_butlast_append_typed" "butlast_append";
val _ = emit "panPtreeConversion_list_size_butlast_typed" "list_size_butlast";
val _ = emit "panPtreeConversion_list_size_MEM_typed" "list_size_MEM";
