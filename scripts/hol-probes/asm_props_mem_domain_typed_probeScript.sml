(* Typed source typing for the asmProps memory-domain independence chain:
   mem_op_outside_mem_domain, inst_outside_mem_domain, asm_outside_mem_domain,
   asm_step_outside_mem_domain and RTC_asm_step_outside_mem_domain. *)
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

val _ = emit "mem_op_outside_mem_domain_typed" "mem_op_outside_mem_domain";
val _ = emit "inst_outside_mem_domain_typed" "inst_outside_mem_domain";
val _ = emit "asm_outside_mem_domain_typed" "asm_outside_mem_domain";
val _ = emit "asm_step_outside_mem_domain_typed" "asm_step_outside_mem_domain";
val _ = emit "RTC_asm_step_outside_mem_domain_typed" "RTC_asm_step_outside_mem_domain";
