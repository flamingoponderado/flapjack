(* Typed source declarations for stackSem state/program helpers (task 273).

   unset_var_def (:725), read_stack_def (:1144), read_stack_space_def (:1148)
   and STOP_def (:663) are the small helpers ported as unsetVar, readStack,
   readStackSpace and stackStop.  This probe captures their inferred carrier
   typing on the stackSem state, so the manifest rows do not borrow the
   differently-shaped wordSem captures (whose state has `locals`, not `regs`).
*)
load "preamble";
load "stackSemTheory";
open HolKernel Parse boolLib bossLib;
open preamble stackSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="stackSem",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by stackSem")
  | SOME (th,_) => show label th;

val _ = emit "stack_sem_unset_var_def_typed" "unset_var_def";
val _ = emit "stack_sem_read_stack_def_typed" "read_stack_def";
val _ = emit "stack_sem_read_stack_space_def_typed" "read_stack_space_def";
val _ = emit "stack_sem_STOP_def_typed" "STOP_def";
