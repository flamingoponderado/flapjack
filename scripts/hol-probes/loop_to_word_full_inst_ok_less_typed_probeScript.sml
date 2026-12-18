(* Typed source declaration for loop_to_wordProofScript's full_imp_inst_ok_less. *)
load "loop_to_wordProofTheory";
open HolKernel Parse boolLib bossLib;
open loop_to_wordProofTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "full_imp_inst_ok_less_typed" "loop_to_wordProof" "full_imp_inst_ok_less";
