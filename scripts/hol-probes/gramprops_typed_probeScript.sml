(* Typed captures for gramProps reviewed rows (task 273): the fringe-length
   lemma that pegSound's rfringe_length_not_nullable builds on. *)
load "gramPropsTheory";
open HolKernel Parse boolLib bossLib;
open gramPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "fringe_length_not_nullable_typed" "gramProps" "fringe_length_not_nullable";
val _ = emitIn "fringe_length_ptree_typed" "gramProps" "fringe_length_ptree";
val _ = emitIn "parsing_ind_typed" "gramProps" "parsing_ind";
