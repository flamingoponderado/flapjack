(* Typed source typing for bviSem's bvl_to_bvi_def and bviProps' bvl_to_bvi_*
   component theorems. *)
load "preamble";
load "bviSemTheory";
load "bviPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble bviSemTheory bviPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch thy name = DB.lookup {Thy=thy,Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitSem label name =
  case fetch "bviSem" name of
    NONE => raise Fail (label ^ " is not exported by bviSem")
  | SOME (th,_) => show label th;

fun emitProps label name =
  case fetch "bviProps" name of
    NONE => raise Fail (label ^ " is not exported by bviProps")
  | SOME (th,_) => show label th;

val _ = emitSem "bvl_to_bvi_def_typed" "bvl_to_bvi_def";
val _ = emitProps "bvl_to_bvi_with_refs_typed" "bvl_to_bvi_with_refs";
val _ = emitProps "bvl_to_bvi_with_clock_typed" "bvl_to_bvi_with_clock";
val _ = emitProps "bvl_to_bvi_with_ffi_typed" "bvl_to_bvi_with_ffi";
val _ = emitProps "bvl_to_bvi_code_typed" "bvl_to_bvi_code";
val _ = emitProps "bvl_to_bvi_clock_typed" "bvl_to_bvi_clock";
