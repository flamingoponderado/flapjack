(* Typed captures for balanced_map balanceL'/balanceR' definitions and theorems. *)
load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib;
open balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

fun capture label _ tm = emit_term label tm;

fun emit_exported label name =
  case DB.lookup {Thy="balanced_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => (print (label ^ "=");
      app (fn h => (print_term h; print " ==> ")) (hyp th);
      print_term (concl th); print "\n");

val _ = emit_exported "balanceL_prime_def_typed" "balanceL'_def";
val _ = capture "balanceL_prime_thm_typed" "balanceL'_thm"
  ``!k v l r. balanceL k v l r = balanceL' k v l r``;
val _ = emit_exported "balanceR_prime_def_typed" "balanceR'_def";
val _ = capture "balanceR_prime_thm_typed" "balanceR'_thm"
  ``!k v l r. balanceR k v l r = balanceR' k v l r``;

val _ = OS.Process.exit OS.Process.success;
