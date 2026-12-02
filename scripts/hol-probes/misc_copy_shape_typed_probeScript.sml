(* Typed source declaration for misc$shape_eq_copy_shape (task 266/268).

   shape_eq_copy_shape (miscScript.sml:3937) is
   `!t1 t2. domain t1 = domain t2 ==> eq_shape (copy_shape t1 t2) t2`, built on
   the [local] helpers eq_shape_copy_shape and num_lemma.  This probe captures
   the exported theorem's inferred carrier typing (both trees are `α num_map`).
*)
load "preamble";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
open preamble miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="misc",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by misc")
  | SOME (th,_) => show label th;

val _ = emit "shape_eq_copy_shape_typed" "shape_eq_copy_shape";
