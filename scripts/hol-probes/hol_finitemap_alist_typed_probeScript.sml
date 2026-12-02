(* Typed statements of the HOL `alist`/`finite_map` declarations ported in
   `Flapjack/FiniteMap/*.lean` that the existing finite_map probe does not cover,
   from the built HOL4 core theories (no rebuild). *)
load "alistTheory";
load "finite_mapTheory";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
fun show_thm label th =
  if null (hyp th) then (print label; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show_thm "ALOOKUP_def_typed=" alistTheory.ALOOKUP_def;
val _ = show_thm "ALOOKUP_APPEND_typed=" alistTheory.ALOOKUP_APPEND;
val _ = show_thm "ALOOKUP_MEM_typed=" alistTheory.ALOOKUP_MEM;
val _ = show_thm "ALOOKUP_ALL_DISTINCT_MEM_typed=" alistTheory.ALOOKUP_ALL_DISTINCT_MEM;
val _ = show_thm "alist_to_fmap_def_typed=" alistTheory.alist_to_fmap_def;
val _ = show_thm "alist_to_fmap_APPEND_typed=" alistTheory.alist_to_fmap_APPEND;
val _ = show_thm "FUPDATE_LIST_typed=" finite_mapTheory.FUPDATE_LIST;
val _ = show_thm "FCARD_FUPDATE_typed=" finite_mapTheory.FCARD_FUPDATE;
val _ = show_thm "FUNION_alist_to_fmap_typed=" alistTheory.FUNION_alist_to_fmap;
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
