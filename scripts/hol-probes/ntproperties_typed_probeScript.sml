(* Typed source declarations for NTpropertiesScript (task 273): the `firstSet`
   definition, which pegComplete's `nestoppers`/`stoppers` build on. *)
load "NTpropertiesTheory";
open HolKernel Parse boolLib bossLib;
open NTpropertiesTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "firstSet_def_typed" "NTproperties" "firstSet_def";
val _ = emitIn "firstSet_nonempty_fringe_typed" "NTproperties" "firstSet_nonempty_fringe";
val _ = emitIn "IN_firstSet_typed" "NTproperties" "IN_firstSet";
val _ = emitIn "nullable_def_typed" "NTproperties" "nullable_def";
