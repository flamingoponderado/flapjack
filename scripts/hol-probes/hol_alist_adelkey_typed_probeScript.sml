(* Typed statements of the HOL `alist` `ADELKEY` cluster ported in
   `Flapjack/FiniteMap/AlistExact/Delete.lean`, from the built HOL4 core
   theories (no rebuild). *)
load "alistTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
fun show_thm label th =
  if null (hyp th) then (print label; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show_thm "ADELKEY_def_typed=" alistTheory.ADELKEY_def;
val _ = show_thm "MEM_ADELKEY_typed=" alistTheory.MEM_ADELKEY;
val _ = show_thm "ALOOKUP_ADELKEY_typed=" alistTheory.ALOOKUP_ADELKEY;
val _ = show_thm "ADELKEY_AFUPDKEY_same_typed=" alistTheory.ADELKEY_AFUPDKEY_same;
val _ = show_thm "ADELKEY_unchanged_typed=" alistTheory.ADELKEY_unchanged;
val _ = show_thm "ADELKEY_AFUPDKEY_typed=" alistTheory.ADELKEY_AFUPDKEY;
