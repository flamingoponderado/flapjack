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
val _ = show "word_state_rel_get_var_typed" word_elimProofTheory.word_state_rel_get_var;
val _ = show "word_state_rel_get_store_typed" word_elimProofTheory.word_state_rel_get_store;
val _ = show "word_state_rel_get_vars_typed" word_elimProofTheory.word_state_rel_get_vars;
val _ = show "word_state_rel_set_var_typed" word_elimProofTheory.word_state_rel_set_var;
val _ = show "word_state_rel_set_var_word_typed" word_elimProofTheory.word_state_rel_set_var_word;
val _ = show "word_state_rel_set_fp_var_typed" word_elimProofTheory.word_state_rel_set_fp_var;
val _ = show "word_state_rel_get_fp_var_typed" word_elimProofTheory.word_state_rel_get_fp_var;
val _ = show "word_state_rel_mem_load_typed" word_elimProofTheory.word_state_rel_mem_load;
val _ = show "word_state_rel_mem_load_32_typed" word_elimProofTheory.word_state_rel_mem_load_32;
val _ = show "word_state_rel_assign_NONE_typed" word_elimProofTheory.word_state_rel_assign_NONE;
val _ = show "word_state_rel_set_vars_typed" word_elimProofTheory.word_state_rel_set_vars;
val _ = show "word_state_rel_inst_NONE_typed" word_elimProofTheory.word_state_rel_inst_NONE;
val _ = show "word_state_rel_assign_SOME_typed" word_elimProofTheory.word_state_rel_assign_SOME;
val _ = show "word_state_rel_inst_SOME_typed" word_elimProofTheory.word_state_rel_inst_SOME;
val _ = show "get_memory_write_bytearray_lemma_typed" word_elimProofTheory.get_memory_write_bytearray_lemma;
val _ = show "stack_list_rearrange_lemma_typed" word_elimProofTheory.stack_list_rearrange_lemma;
val _ = show "word_state_rel_alloc_typed" word_elimProofTheory.word_state_rel_alloc;
val _ = show "const_writes_eq_Loc_typed" word_elimProofTheory.const_writes_eq_Loc;
val _ = show "word_state_rel_pop_env_NONE_typed" word_elimProofTheory.word_state_rel_pop_env_NONE;
val _ = show "word_state_rel_pop_env_typed" word_elimProofTheory.word_state_rel_pop_env;
val _ = show "word_state_rel_jump_exc_typed" word_elimProofTheory.word_state_rel_jump_exc;
val _ = show "word_state_rel_word_exp_typed" word_elimProofTheory.word_state_rel_word_exp;
