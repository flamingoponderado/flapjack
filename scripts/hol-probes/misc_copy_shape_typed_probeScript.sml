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

(* Typed replays of the [local] helpers (not exported by miscTheory). *)
fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");
val _ = show_term "domain_EMPTY_lookup_typed"
  (Parse.Term `!t. domain t = {} ==> !x. lookup x t = NONE`);
val _ = show_term "lookup_copy_shape_LN_typed"
  (Parse.Term `!s n. lookup n (copy_shape LN s) = NONE`);
val _ = show_term "eq_shape_copy_shape_typed"
  (Parse.Term `!s. domain s = {} ==> eq_shape (copy_shape LN s) s`);
val _ = show_term "num_lemma_typed"
  (Parse.Term `(!n. 0 <> 2 * n + 2 /\ 0 <> 2 * n + 1) /\
     (!n m. 2 * n + 2 = 2 * m + 2 <=> (m = n)) /\
     (!n m. 2 * n + 1 = 2 * m + 1 <=> (m = n)) /\
     (!n m. 2 * n + 2 <> 2 * m + 1)`);
