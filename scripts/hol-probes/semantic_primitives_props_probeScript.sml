(* Typed captures for the state, abort and FFI laws of HOL's `do_app`.

   `semanticPrimitivesPropsTheory` is built in the probe build, so the six
   exported theorems are printed directly from the theory rather than replayed
   from parsed terms. *)
load "semanticPrimitivesPropsTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show_thm label th =
  if null (hyp th) then (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val _ = show_thm "do_app_not_timeout_typed" semanticPrimitivesPropsTheory.do_app_not_timeout;
val _ = show_thm "do_app_type_error_typed" semanticPrimitivesPropsTheory.do_app_type_error;
val _ = show_thm "do_app_NONE_ffi_typed" semanticPrimitivesPropsTheory.do_app_NONE_ffi;
val _ = show_thm "do_app_ffi_unchanged_typed" semanticPrimitivesPropsTheory.do_app_ffi_unchanged;
val _ = show_thm "do_app_SOME_ffi_same_typed" semanticPrimitivesPropsTheory.do_app_SOME_ffi_same;
val _ = show_thm "do_app_ffi_changed_typed" semanticPrimitivesPropsTheory.do_app_ffi_changed;
