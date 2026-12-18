(* Typed source typing for the asmProps byte-region chain:
   read_bytearray_IMP_bytes_in_memory. *)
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

val _ = emit "read_bytearray_IMP_bytes_in_memory_typed" "read_bytearray_IMP_bytes_in_memory";
