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
val _ = emitSem "bvi_to_bvl_def_typed" "bvi_to_bvl_def";
val _ = emitProps "bvi_to_bvl_refs_typed" "bvi_to_bvl_refs";
val _ = emitProps "bvi_to_bvl_code_typed" "bvi_to_bvl_code";
val _ = emitProps "bvi_to_bvl_clock_typed" "bvi_to_bvl_clock";
val _ = emitProps "bvi_to_bvl_ffi_typed" "bvi_to_bvl_ffi";
val _ = emitProps "bvi_to_bvl_to_bvi_with_ffi_typed" "bvi_to_bvl_to_bvi_with_ffi";
val _ = emitProps "domain_bvi_to_bvl_code_typed" "domain_bvi_to_bvl_code";
val _ = emitProps "bvl_to_bvi_id_typed" "bvl_to_bvi_id";
