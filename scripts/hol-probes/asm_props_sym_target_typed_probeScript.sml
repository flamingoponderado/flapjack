(* Typed source typing for asmProps' sym_target_state_rel (:183) and
   RTC_asm_step_consts (:410). *)
load "preamble";
load "asmPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble asmPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="asmProps",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by asmProps")
  | SOME (th,_) => show label th;

val _ = emit "sym_target_state_rel_typed" "sym_target_state_rel";
val _ = emit "RTC_asm_step_consts_typed" "RTC_asm_step_consts";
