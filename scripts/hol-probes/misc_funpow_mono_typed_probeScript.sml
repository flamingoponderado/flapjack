(* Typed captures for the misc$FUNPOW_mono and misc$FUNPOW_refl_trans_chain
   reviewed rows.  Both are exported theorems of miscTheory; the captures show
   the relation-valued iterate and the transitive/reflexive premise. *)
load "preamble";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="misc",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "FUNPOW_mono_typed" "FUNPOW_mono";
val _ = emit_exported "FUNPOW_refl_trans_chain_typed" "FUNPOW_refl_trans_chain";
