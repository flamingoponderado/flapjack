load "preamble";
load "pan_itreeSemTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open pan_itreeSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
fun tvs th =
  String.concatWith ", "
    (map (fn a => type_to_string a) (type_vars_in_term (concl th)));
val _ = print "is_valid_value_defs TYPES: ";
val _ = print (tvs pan_itreeSemTheory.is_valid_value_defs);
val _ = print "\n";
val _ = print "kvar_defs2 TYPES: ";
val _ = print (tvs pan_itreeSemTheory.kvar_defs2);
val _ = print "\n";
val _ = print "empty_locals_defs TYPES: ";
val _ = print (tvs pan_itreeSemTheory.empty_locals_defs);
val _ = print "\n";
