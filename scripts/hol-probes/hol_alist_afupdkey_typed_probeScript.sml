(* Typed statements of the HOL `alist` `AFUPDKEY` cluster and the two
   `miscScript` element laws ported in `Flapjack/FiniteMap/AlistExact/Update.lean`,
   from the built HOL4 core theories (no rebuild). *)
load "alistTheory";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
fun show_thm label th =
  if null (hyp th) then (print label; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show_thm "AFUPDKEY_def_typed=" alistTheory.AFUPDKEY_def;
val _ = show_thm "AFUPDKEY_ALOOKUP_typed=" alistTheory.AFUPDKEY_ALOOKUP;
val _ = show_thm "MAP_FST_AFUPDKEY_typed=" alistTheory.MAP_FST_AFUPDKEY;
val _ = show_thm "AFUPDKEY_unchanged_typed=" alistTheory.AFUPDKEY_unchanged;
val _ = show_thm "AFUPDKEY_o_typed=" alistTheory.AFUPDKEY_o;
val _ = show_thm "AFUPDKEY_eq_typed=" alistTheory.AFUPDKEY_eq;
val _ = show_thm "AFUPDKEY_I_typed=" alistTheory.AFUPDKEY_I;
val _ = show_thm "LENGTH_AFUPDKEY_typed=" alistTheory.LENGTH_AFUPDKEY;
val _ = show_thm "AFUPDKEY_comm_typed=" alistTheory.AFUPDKEY_comm;
val _ = show_thm "FST_EL_AFUPDKEY_typed=" miscTheory.FST_EL_AFUPDKEY;
val _ = show_thm "EL_AFUPDKEY_unchanged_typed=" miscTheory.EL_AFUPDKEY_unchanged;
