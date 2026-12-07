(* Typed source declarations for word_elimProof. *)
load "preamble";
load "word_elimProofTheory";
open HolKernel Parse boolLib bossLib;
open preamble word_elimProofTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

fun show_type label term = (print (label ^ "="); print_type (type_of term); print "\n");

val _ = show "get_store_def_typed" word_elimProofTheory.get_store_def;
val _ = show "get_memory_def_typed" word_elimProofTheory.get_memory_def;
val _ = show "find_loc_state_def_typed" word_elimProofTheory.find_loc_state_def;
val _ = show "gc_no_new_locs_def_typed" word_elimProofTheory.gc_no_new_locs_def;
val _ = show "word_state_rel_def_typed" word_elimProofTheory.word_state_rel_def;
val _ = show "domain_get_store_typed" word_elimProofTheory.domain_get_store;
val _ = show "get_store_update_typed" word_elimProofTheory.get_store_update;
val _ = show "domain_get_memory_typed" word_elimProofTheory.domain_get_memory;
val _ = show "get_memory_update_typed" word_elimProofTheory.get_memory_update;
val _ = show "domain_find_loc_state_typed" word_elimProofTheory.domain_find_loc_state;
