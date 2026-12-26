(* Typed capture for itree_semanticsEquivScript's local evaluate_decs_NIL. *)
load "preamble";
load "bigStepTheory";
load "smallStepTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]);
   print "\n");

val _ = replay "evaluate_decs_NIL_typed"
  "!(ck :bool) (env :v sem_env) (st :'a state) \
   \ (res :'a state # (v sem_env, v) result). \
   \ evaluate_decs ck env st [] res <=> \
   \ res = (st, Rval (empty_dec_env :v sem_env))";
