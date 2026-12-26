(* Typed captures for bigSmallEquivScript.sml. *)
load "preamble";
load "bigSmallEquivTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "bigSmallEquiv", Name = name} of
    NONE => raise Fail (label ^ " is not exported by bigSmallEquiv")
  | SOME (th, _) => show label th;

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]);
   print "\n");

val _ = replay "result_cases_typed"
  "!r. \
   \   (?s v. r = (s, Rval v)) ∨ \
   \   (?s v. r = (s, Rerr (Rraise v))) ∨ \
   \   (?s a. r = (s, Rerr (Rabort a)))";
val _ = emit "to_small_st_def_typed" "to_small_st_def";
val _ = emit "to_small_st_with_clock_typed" "to_small_st_with_clock";
val _ = emit "to_small_res_def_typed" "to_small_res_def";
val _ = replay "do_opapp_too_many_typed"
  "!vs'. do_opapp (REVERSE (v''::vs') ++ [v'] ++ [v]) = NONE";
val _ = replay "opClass_op_Force_typed"
  "opClass op Force ⇔ op = ThunkOp ForceThunk";
