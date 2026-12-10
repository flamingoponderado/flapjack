(* Typed source declarations for misc (task 148). *)
load "preamble";
load "miscTheory";
load "comparisonTheory";
load "numposrepTheory";
load "bitTheory";
open HolKernel Parse boolLib bossLib;
open preamble miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="misc",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by misc")
  | SOME (th,_) => show label th;

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype of misc")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = emit "subspt_domain_SUBSET_typed" "subspt_domain_SUBSET";
val _ = emit "DISJOINT_IMAGE_SUC_typed" "DISJOINT_IMAGE_SUC";
val _ = emit "IMAGE_SUC_SUBSET_UNION_typed" "IMAGE_SUC_SUBSET_UNION";
val _ = emit "toAList_domain_typed" "toAList_domain";
val _ = emit "make_even_def_typed" "make_even_def";
val _ = emit "EVEN_make_even_typed" "EVEN_make_even";
val _ = emit "opt_bind_def_typed" "opt_bind_def";
val _ = emit "enumerate_def_typed" "enumerate_def";
val _ = emit "lookup_vars_def_typed" "lookup_vars_def";
val _ = emit "anub_def_typed" "anub_def";
val _ = emit "anub_all_distinct_keys_typed" "anub_all_distinct_keys";
val _ = dt_label "app_list_typed" "app_list";
val _ = emit "append_def_typed" "append_def";
val _ = emit "append_thm_typed" "append_thm";
val _ = emit "append_aux_def_typed" "append_aux_def";
val _ = emit "append_aux_thm_typed" "append_aux_thm";
val _ = emit "asm_write_bytearray_def_typed" "asm_write_bytearray_def";
val _ = emit "bytes_in_mem_def_typed" "bytes_in_mem_def";
val _ = emit "bytes_in_mem_IMP_typed" "bytes_in_mem_IMP";
val _ = emit "bytes_in_memory_def_typed" "bytes_in_memory_def";
val _ = emit "bytes_in_memory_APPEND_typed" "bytes_in_memory_APPEND";
val _ = emit "bytes_in_memory_change_mem_typed" "bytes_in_memory_change_mem";
val _ = emit "bytes_in_memory_in_domain_typed" "bytes_in_memory_in_domain";
val _ = emit "bytes_in_memory_EL_typed" "bytes_in_memory_EL";
val _ = emit "find_index_def_typed" "find_index_def";
val _ = emit "find_index_APPEND_typed" "find_index_APPEND";
val _ = emit "find_index_LESS_LENGTH_typed" "find_index_LESS_LENGTH";
val _ = emit "find_index_ALL_DISTINCT_EL_eq_typed" "find_index_ALL_DISTINCT_EL_eq";
val _ = emit "find_index_MEM_typed" "find_index_MEM";
val _ = emit "find_index_shift_typed" "find_index_shift";
val _ = emit "find_index_shift_0_typed" "find_index_shift_0";
val _ = emit "find_index_is_MEM_typed" "find_index_is_MEM";
val _ = emit "FLAT_REPLICATE_NIL_typed" "FLAT_REPLICATE_NIL";
val _ = emit "FOLDR_MAX_0_MAX_LIST_typed" "FOLDR_MAX_0_MAX_LIST";
val _ = emit "get_byte_set_byte_diff_typed" "get_byte_set_byte_diff";
val _ = emit "good_dimindex_get_byte_set_byte_typed" "good_dimindex_get_byte_set_byte";
val _ = emit "good_dimindex_def_typed" "good_dimindex_def";
val _ = emit "LLOOKUP_def_typed" "LLOOKUP_def";
val _ = emit "LLOOKUP_DROP_typed" "LLOOKUP_DROP";
val _ = emit "LLOOKUP_LUPDATE_typed" "LLOOKUP_LUPDATE";
val _ = emit "LLOOKUP_TAKE_IMP_typed" "LLOOKUP_TAKE_IMP";
val _ = emit "list_subset_def_typed" "list_subset_def";
val _ = emit "lookup_any_def_typed" "lookup_any_def";
val _ = emit "max3_def_typed" "max3_def";
val _ = emit "the_def_typed" "the_def";
val _ = emit "IMP_OPT_MMAP_EQ_typed" "IMP_OPT_MMAP_EQ";
val _ = emit "OPT_MMAP_CONG_typed" "OPT_MMAP_CONG";
val _ = emit "PERM_PART_typed" "PERM_PART";
val _ = emit "PERM_PARTITION_typed" "PERM_PARTITION";
val _ = emit "shift_seq_def_typed" "shift_seq_def";
val _ = emit "fromList2_def_typed" "fromList2_def";
val _ = emit "alist_insert_REVERSE_typed" "alist_insert_REVERSE";
val _ = emit "domain_fromList2_typed" "domain_fromList2";
val _ = emit "EVEN_fromList2_typed" "EVEN_fromList2";
val _ = emit "TAKE_FLAT_REPLICATE_LEQ_typed" "TAKE_FLAT_REPLICATE_LEQ";
val _ = emit "UNCURRY_eq_pair_typed" "UNCURRY_eq_pair";
val _ = emit "word_list_def_typed" "word_list_def";
val _ = emit "word_list_exists_def_typed" "word_list_exists_def";
val _ = emit "read_bytearray_def_typed" "read_bytearray_def";
val _ = emit "read_bytearray_LENGTH_typed" "read_bytearray_LENGTH";
val _ = emit "fun2set_disjoint_union_typed" "fun2set_disjoint_union";
val _ = emit "UPDATE_LIST_def_typed" "UPDATE_LIST_def";
val _ = emit "UPDATE_LIST_THM_typed" "UPDATE_LIST_THM";
val _ = emit "APPLY_UPDATE_LIST_ALOOKUP_typed" "APPLY_UPDATE_LIST_ALOOKUP";
val _ = emit "MOD_SUB_LEMMA_typed" "MOD_SUB_LEMMA";
val _ = emit "DISJOINT_INTER_typed" "DISJOINT_INTER";
val _ = emit "IMP_MULT_DIV_LESS_typed" "IMP_MULT_DIV_LESS";
val _ = emit "DIV_LESS_DIV_typed" "DIV_LESS_DIV";
val _ = emit "WORD_LS_IMP_typed" "WORD_LS_IMP";
val _ = emit "SmartAppend_def_typed" "SmartAppend_def";

(* Task 273: elementary tuple, num, list and set facts. *)
val _ = emit "FST_pair_typed" "FST_pair";
val _ = emit "SND_pair_typed" "SND_pair";
val _ = emit "FST_triple_typed" "FST_triple";
val _ = emit "SND_triple_typed" "SND_triple";
val _ = emit "LESS_1_typed" "LESS_1";
val _ = emit "MEM_REPLICATE_EQ_typed" "MEM_REPLICATE_EQ";
val _ = emit "LENGTH_TAKE_EQ_MIN_typed" "LENGTH_TAKE_EQ_MIN";
val _ = emit "w2n_lt_256_typed" "w2n_lt_256";
val _ = emit "IMP_IMP_typed" "IMP_IMP";
val _ = emit "SUBSET_IMP_typed" "SUBSET_IMP";
val _ = emit "DROP_NIL_typed" "DROP_NIL";
val _ = emit "times_add_o_typed" "times_add_o";
val _ = emit "FST_5tup_typed" "FST_5tup";
val _ = emit "SND_FST_pair_typed" "SND_FST_pair";
val _ = emit "plus_compose_typed" "plus_compose";
val _ = emit "option_case_NONE_F_typed" "option_case_NONE_F";
val _ = emit "MAP_FST_I_PAIR_MAP_typed" "MAP_FST_I_PAIR_MAP";
val _ = emit "FLAT_MAP_SING_typed" "FLAT_MAP_SING";
val _ = emit "FLAT_MAP_NIL_typed" "FLAT_MAP_NIL";
val _ = emit "ZIP_MAP_FST_SND_EQ_typed" "ZIP_MAP_FST_SND_EQ";
val _ = emit "MAP_EQ_ID_typed" "MAP_EQ_ID";
val _ = emit "SUM_REPLICATE_typed" "SUM_REPLICATE";
val _ = emit "SUM_MAP_LENGTH_REPLICATE_typed" "SUM_MAP_LENGTH_REPLICATE";
val _ = emit "EL_CONS_IF_typed" "EL_CONS_IF";
val _ = emit "EVERY_LAST_typed" "EVERY_LAST";
val _ = emit "revdroprev_typed" "revdroprev";
val _ = emit "o_PAIR_MAP_typed" "o_PAIR_MAP";
val _ = emit "EVERY_FST_SND_typed" "EVERY_FST_SND";
val _ = emit "EVERY_ZIP_typed" "EVERY_ZIP";
val _ = emit "EXISTS_ZIP_typed" "EXISTS_ZIP";
val _ = emit "TWOxDIV2_typed" "TWOxDIV2";
val _ = emit "DROP_EMPTY_typed" "DROP_EMPTY";
val _ = emit "DROP_IMP_LESS_LENGTH_typed" "DROP_IMP_LESS_LENGTH";
val _ = emit "MULT_DIV_MULT_LEMMA_typed" "MULT_DIV_MULT_LEMMA";
val _ = emit "ADD_MOD_EQ_LEMMA_typed" "ADD_MOD_EQ_LEMMA";
val _ = emit "SUM_MOD_typed" "SUM_MOD";
val _ = emit "LENGTH_enumerate_typed" "LENGTH_enumerate";
val _ = emit "MEM_enumerate_IMP_typed" "MEM_enumerate_IMP";
val _ = emit "DROP_EQ_CONS_IMP_DROP_SUC_typed" "DROP_EQ_CONS_IMP_DROP_SUC";
val _ = emit "LUPDATE_APPEND_typed" "LUPDATE_APPEND";
val _ = emit "DROP_LUPDATE_typed" "DROP_LUPDATE";
val _ = emit "ALOOKUP_SNOC_typed" "ALOOKUP_SNOC";
val _ = emit "ALOOKUP_ZIP_FAIL_typed" "ALOOKUP_ZIP_FAIL";
val _ = emit "map_fst_typed" "map_fst";
val _ = emit "map_some_eq_typed" "map_some_eq";
val _ = emit "MAP_EQ_MAP_IMP_typed" "MAP_EQ_MAP_IMP";
val _ = emit "OPTION_MAP_INJ_typed" "OPTION_MAP_INJ";
val _ = emit "the_OPTION_MAP_typed" "the_OPTION_MAP";
val _ = emit "MEM_REPLICATE_IMP_typed" "MEM_REPLICATE_IMP";
val _ = emit "MAP_K_REPLICATE_typed" "MAP_K_REPLICATE";
val _ = emit "SUM_MAP_K_typed" "SUM_MAP_K";
val _ = emit "OPTION_MAP_I_typed" "OPTION_MAP_I";
val _ = emit "TL_DROP_SUC_typed" "TL_DROP_SUC";
val _ = emit "ALL_DISTINCT_FLAT_EVERY_typed" "ALL_DISTINCT_FLAT_EVERY";
val _ = emit "OPT_MMAP_SOME_typed" "OPT_MMAP_SOME";
val _ = emit "insert_atI_def_typed" "insert_atI_def";
val _ = emit "LENGTH_insert_atI_typed" "LENGTH_insert_atI";
val _ = emit "insert_atI_NIL_typed" "insert_atI_NIL";
val _ = emit "insert_atI_end_typed" "insert_atI_end";
val _ = emit "OPT_MMAP_MAP_o_typed" "OPT_MMAP_MAP_o";
val _ = emit "list_inter_def_typed" "list_inter_def";
val _ = emit "list_set_eq_def_typed" "list_set_eq_def";
val _ = emit "any_el_def_typed" "any_el_def";
val _ = emit "option_fold_def_typed" "option_fold_def";
val _ = emit "steps_rel_def_typed" "steps_rel_def";
val _ = emit "DROP_IMP_EL_typed" "DROP_IMP_EL";
val _ = emit "HD_LUPDATE_typed" "HD_LUPDATE";
val _ = emit "zlookup_def_typed" "zlookup_def";
val _ = emit "tlookup_def_typed" "tlookup_def";
val _ = emit "steps_def_typed" "steps_def";
val _ = emit "LAST_MAP_SND_steps_FOLDL_typed" "LAST_MAP_SND_steps_FOLDL";
val _ = emit "LLOOKUP_EQ_EL_typed" "LLOOKUP_EQ_EL";
val _ = emit "LLOOKUP_THM_typed" "LLOOKUP_THM";
val _ = emit "IN_option_rwt2_typed" "IN_option_rwt2";
val _ = emit "find_index_APPEND_same_typed" "find_index_APPEND_same";
val _ = emit "between_def_typed" "between_def";
val _ = emit "IN_between_typed" "IN_between";
val _ = emit "ALOOKUP_EXISTS_IFF_typed" "ALOOKUP_EXISTS_IFF";
val _ = emit "LAST_CONS_alt_typed" "LAST_CONS_alt";
val _ = emit "NOT_MEM_findi_IFF_typed" "NOT_MEM_findi_IFF";
val _ = emit "NOT_MEM_findi_typed" "NOT_MEM_findi";
val _ = emit "EL_enumerate_typed" "EL_enumerate";
val _ = emit "MEM_enumerate_typed" "MEM_enumerate";
val _ = emit "MAP_enumerate_MAPi_typed" "MAP_enumerate_MAPi";
val _ = emit "MAPi_enumerate_MAP_typed" "MAPi_enumerate_MAP";
val _ = emit "ALOOKUP_enumerate_typed" "ALOOKUP_enumerate";
val _ = emit "EXP2_EVEN_typed" "EXP2_EVEN";
val _ = emit "OPTION_CHOICE_EQUALS_OPTION_typed" "OPTION_CHOICE_EQUALS_OPTION";
val _ = emit "map_some_eq_append_typed" "map_some_eq_append";
val _ = emit "the_nil_eq_cons_typed" "the_nil_eq_cons";
val _ = emit "find_index_INDEX_FIND_typed" "find_index_INDEX_FIND";
val _ = emit "find_index_NOT_MEM_typed" "find_index_NOT_MEM";
val _ = emit "find_index_MAP_inj_typed" "find_index_MAP_inj";
val _ = emit "INDEX_FIND_CONS_EQ_SOME_typed" "INDEX_FIND_CONS_EQ_SOME";
val _ = emit "THE_find_index_suff_typed" "THE_find_index_suff";
val _ = emit "find_index_APPEND2_typed" "find_index_APPEND2";
val _ = emit "SmartAppend_thm_typed" "SmartAppend_thm";
val _ = emit "SmartAppend_Nil_typed" "SmartAppend_Nil";
val _ = emit "tlookup_id_typed" "tlookup_id";
val _ = emit "tlookup_bij_suff_typed" "tlookup_bij_suff";
val _ = emit "tlookup_bij_iff_typed" "tlookup_bij_iff";
val _ = emit "INJ_has_fmap_linv_typed" "INJ_has_fmap_linv";
val _ = emit "has_fmap_linv_inj_typed" "has_fmap_linv_inj";
val _ = emit "fmap_linv_def_typed" "fmap_linv_def";
val _ = emit "fmap_linv_FAPPLY_typed" "fmap_linv_FAPPLY";
val _ = emit "FUN_FMAP_FAPPLY_FEMPTY_FAPPLY_typed" "FUN_FMAP_FAPPLY_FEMPTY_FAPPLY";
val _ = emit "TotOrd_sum_typed" "TotOrd_sum";
val _ = emit "TotOrd_num_cmp_typed" "TotOrd_num_cmp";
val _ = emit "num_cmp_thm_typed" "num_cmp_thm";
val _ = emitIn "num_cmp_def_typed" "comparison" "num_cmp_def";
val _ = emitIn "num_from_bin_list_def_typed" "numposrep" "num_from_bin_list_def";
val _ = emitIn "l2n_lt_typed" "numposrep" "l2n_lt";
val _ = emitIn "NOT_BIT_GT_TWOEXP_typed" "bit" "NOT_BIT_GT_TWOEXP";
val _ = emit "BIT_num_from_bin_list_leading_typed" "BIT_num_from_bin_list_leading";
val _ = emit "every_shim_typed" "every_shim";
val _ = emit "every_shim2_typed" "every_shim2";
val _ = emit "MEM_ZIP2_typed" "MEM_ZIP2";
val _ = emit "insert_atI_CONS_typed" "insert_atI_CONS";
val _ = emit "insert_atI_app_typed" "insert_atI_app";
val _ = emit "LESS_EQ_LENGTH_typed" "LESS_EQ_LENGTH";
val _ = emit "LESS_LENGTH_typed" "LESS_LENGTH";
val _ = emit "LIST_REL_MEM_typed" "LIST_REL_MEM";
val _ = emit "LIST_REL_MAP_FILTER_NEQ_typed" "LIST_REL_MAP_FILTER_NEQ";
val _ = emit "alist_insert_ALL_DISTINCT_typed" "alist_insert_ALL_DISTINCT";
val _ = emit "n2l_DIV_MOD_typed" "n2l_DIV_MOD";
val _ = emit "Lnext_def_typed" "Lnext_def";
val _ = emit "Lnext_pos_def_typed" "Lnext_pos_def";
val _ = emit "word_ror_eq_any_word64_ror_typed" "word_ror_eq_any_word64_ror";
val _ = emit "LUPDATE_commutes_typed" "LUPDATE_commutes";
val _ = emit "revtakerev_typed" "revtakerev";
val _ = emit "any_el_ALT_typed" "any_el_ALT";
val _ = emit "SUM_MAP_BOUND_typed" "SUM_MAP_BOUND";
val _ = emit "anub_eq_nil_typed" "anub_eq_nil";
val _ = emit "anub_notin_acc_typed" "anub_notin_acc";
val _ = emit "find_index_APPEND1_typed" "find_index_APPEND1";
val _ = emit "MAP_REVERSE_STEP_typed" "MAP_REVERSE_STEP";
val _ = emit "MAPi_ID_typed" "MAPi_ID";
val _ = emit "ALL_DISTINCT_APPEND_APPEND_IMP_typed" "ALL_DISTINCT_APPEND_APPEND_IMP";
val _ = emit "FOLDR_CONS_triple_typed" "FOLDR_CONS_triple";
val _ = emit "MAP_ZIP_SND_triple_typed" "MAP_ZIP_SND_triple";
val _ = emit "is_subseq_def_typed" "is_subseq_def";
val _ = emit "is_subseq_refl_typed" "is_subseq_refl";
val _ = emit "is_subseq_nil_typed" "is_subseq_nil";
val _ = emit "is_subseq_cons_typed" "is_subseq_cons";
val _ = emit "is_subseq_snoc_typed" "is_subseq_snoc";
val _ = emit "is_subseq_append1_typed" "is_subseq_append1";
val _ = emit "is_subseq_append2_typed" "is_subseq_append2";
val _ = emit "is_subseq_IS_SUBLIST_typed" "is_subseq_IS_SUBLIST";
val _ = emit "is_subseq_MEM_typed" "is_subseq_MEM";
val _ = emit "IS_PREFIX_is_subseq_typed" "IS_PREFIX_is_subseq";
val _ = emit "IS_SUBLIST_is_subseq_typed" "IS_SUBLIST_is_subseq";
val _ = emit "is_subseq_ALL_DISTINCT_typed" "is_subseq_ALL_DISTINCT";
val _ = emit "is_subseq_append_suff_typed" "is_subseq_append_suff";
val _ = emit "is_subseq_FLAT_suff_typed" "is_subseq_FLAT_suff";
val _ = emit "plus_0_I_typed" "plus_0_I";
val _ = emit "MOD_2EXP_0_EVEN_typed" "MOD_2EXP_0_EVEN";
val _ = emit "OPTREL_trans_typed" "OPTREL_trans";
val _ = emit "append_SmartAppend_typed" "append_SmartAppend";
val _ = emit "EVERY2_RC_same_typed" "EVERY2_RC_same";
val _ = emit "FOLDL_OPTION_CHOICE_EQ_SOME_IMP_MEM_typed" "FOLDL_OPTION_CHOICE_EQ_SOME_IMP_MEM";
val _ = emit "LENGTH_EQ_FILTER_FILTER_typed" "LENGTH_EQ_FILTER_FILTER";
val _ = emit "FOLDL_invariant_typed" "FOLDL_invariant";
val _ = emit "update_resize_def_typed" "update_resize_def";
val _ = emit "FOLDL_invariant_rest_typed" "FOLDL_invariant_rest";
val _ = emit "n2w_lt_typed" "n2w_lt";
val _ = emit "n2w_le_typed" "n2w_le";
val _ = emit "MAX_LIST_APPEND_typed" "MAX_LIST_APPEND";
val _ = emit "MAX_LIST_SNOC_typed" "MAX_LIST_SNOC";
val _ = emit "MAX_LIST_max_typed" "MAX_LIST_max";
val _ = emit "irreflexive_inv_image_typed" "irreflexive_inv_image";
val _ = emit "EVERY_lookup_vars_typed" "EVERY_lookup_vars";
val _ = emit "ALOOKUP_find_index_NONE_typed" "ALOOKUP_find_index_NONE";
val _ = emit "LASTN_LENGTH_LESS_EQ_typed" "LASTN_LENGTH_LESS_EQ";
val _ = emit "LENGTH_LASTN_LESS_typed" "LENGTH_LASTN_LESS";
fun observe_type label term = (print (label ^ "="); print_type (type_of term); print "\n");
val _ = observe_type "GENLIST_typed" ``GENLIST``;
val _ = emit "GENLIST_eq_MAP_typed" "GENLIST_eq_MAP";
val _ = emit "ZIP_GENLIST1_typed" "ZIP_GENLIST1";
val _ = emit "LIST_REL_GENLIST_I_typed" "LIST_REL_GENLIST_I";
val _ = emit "ALOOKUP_GENLIST_typed" "ALOOKUP_GENLIST";
val _ = emit "LIST_REL_lookup_fromList_typed" "LIST_REL_lookup_fromList";
val _ = emit "LIST_REL_lookup_fromList_MAP_typed" "LIST_REL_lookup_fromList_MAP";
val _ = emit "LIST_REL_FRONT_LAST_typed" "LIST_REL_FRONT_LAST";
val _ = emit "SORTED_inv_image_LESS_PLUS_typed" "SORTED_inv_image_LESS_PLUS";
val _ = emit "SORTED_GENLIST_TIMES_typed" "SORTED_GENLIST_TIMES";
val _ = emit "LASTN_LEMMA_typed" "LASTN_LEMMA";
val _ = emit "LASTN_TL_typed" "LASTN_TL";
val _ = emit "LASTN_ALT_typed" "LASTN_ALT";
val _ = emit "trichotomous_inv_image_typed" "trichotomous_inv_image";
val _ = emit "option_eq_some_typed" "option_eq_some";
val _ = emit "IN_EVEN_typed" "IN_EVEN";
val _ = emit "SUM_COUNT_LIST_typed" "SUM_COUNT_LIST";
val _ = emit "SPLITP_CONS_IMP_typed" "SPLITP_CONS_IMP";
val _ = emit "SND_SPLITP_DROP_typed" "SND_SPLITP_DROP";
val _ = emit "TOKENS_LENGTH_END_typed" "TOKENS_LENGTH_END";
val _ = emit "TOKENS_LENGTH_START_typed" "TOKENS_LENGTH_START";
val _ = emit "FIELDS_NEQ_NIL_typed" "FIELDS_NEQ_NIL";
val _ = emit "LAST_FLAT_typed" "LAST_FLAT";
val _ = emit "MEM_list_size_typed" "MEM_list_size";
val _ = emit "UPDATE_LIST_NOT_MEM_typed" "UPDATE_LIST_NOT_MEM";
val _ = emit "OLEAST_SOME_IMP_typed" "OLEAST_SOME_IMP";
val _ = emit "DISJOINT_set_simp_typed" "DISJOINT_set_simp";
val _ = emit "LOG2_TIMES2_typed" "LOG2_TIMES2";
val _ = emit "MAP_CHR_w2n_11_typed" "MAP_CHR_w2n_11";
val _ = emit "I_PERMUTES_typed" "I_PERMUTES";
val _ = emit "MAP_ZIP_UPDATE_LIST_ALL_DISTINCT_same_typed" "MAP_ZIP_UPDATE_LIST_ALL_DISTINCT_same";
val _ = emit "MAP_FST_enumerate_typed" "MAP_FST_enumerate";
val _ = emit "SUM_SET_IN_LT_typed" "SUM_SET_IN_LT";
val _ = emit "GSPEC_o_typed" "GSPEC_o";
val _ = emit "CARD_IMAGE_EQ_BIJ_typed" "CARD_IMAGE_EQ_BIJ";
val _ = emit "CARD_IMAGE_ID_BIJ_typed" "CARD_IMAGE_ID_BIJ";
val _ = emit "BIJ_UPDATE_typed" "BIJ_UPDATE";
val _ = emit "INJ_UPDATE_typed" "INJ_UPDATE";
val _ = emit "byte_align_extract_typed" "byte_align_extract";
val _ = emit "toPath_fromList_typed" "toPath_fromList";
val _ = emit "lookup_zero_typed" "lookup_zero";
val _ = emit "lookup_copy_shape_typed" "lookup_copy_shape";
val _ = emit "range_def_typed" "range_def";
val _ = emit "range_delete_typed" "range_delete";
val _ = emit "range_insert_typed" "range_insert";
val _ = emit "range_insert_SUBSET_typed" "range_insert_SUBSET";
val _ = emit "splitlines_def_typed" "splitlines_def";
val _ = emit "least_from_def_typed" "least_from_def";
val _ = emit "LEAST_thm_typed" "LEAST_thm";
val _ = emit "all_words_def_typed" "all_words_def";
val _ = emit "eq_shape_def_typed" "eq_shape_def";
val _ = emit "copy_shape_def_typed" "copy_shape_def";
val _ = emit "MEM_ALOOKUP_typed" "MEM_ALOOKUP";
val _ = emit "findi_APPEND_typed" "findi_APPEND";
val _ = emit "LIST_REL_IMP_LAST_typed" "LIST_REL_IMP_LAST";
val _ = emit "MULT_LE_EXP_typed" "MULT_LE_EXP";
val _ = emit "IS_PREFIX_THM_typed" "IS_PREFIX_THM";
val _ = emit "FILTER_EL_EQ_typed" "FILTER_EL_EQ";
val _ = emit "list_subset_LENGTH_typed" "list_subset_LENGTH";
val _ = emit "RTC_invariant_typed" "RTC_invariant";
val _ = emit "RTC_RSUBSET_typed" "RTC_RSUBSET";
val _ = emit "MOD_MINUS_typed" "MOD_MINUS";
val _ = emit "MEM_anub_ALOOKUP_typed" "MEM_anub_ALOOKUP";
val _ = emit "ALOOKUP_anub_typed" "ALOOKUP_anub";
val _ = emit "anub_tl_anub_typed" "anub_tl_anub";
val _ = emit "EVERY_anub_suff_typed" "EVERY_anub_suff";
val _ = emit "SPLIT_LIST_typed" "SPLIT_LIST";
val _ = emit "every_zip_split_typed" "every_zip_split";
val _ = emit "SPLITP_TAKE_DROP_typed" "SPLITP_TAKE_DROP";
val _ = emit "FST_SPLITP_DROP_typed" "FST_SPLITP_DROP";
val _ = emit "find_index_ALL_DISTINCT_REVERSE_typed" "find_index_ALL_DISTINCT_REVERSE";
val _ = emit "ALOOKUP_find_index_SOME_typed" "ALOOKUP_find_index_SOME";
val _ = emit "LUPDATE_insert_commute_typed" "LUPDATE_insert_commute";
val _ = emit "INJ_MAP_EQ_2_typed" "INJ_MAP_EQ_2";
val _ = emit "FOLDR_CONS_5tup_typed" "FOLDR_CONS_5tup";
val _ = emit "eq_shape_map_typed" "eq_shape_map";
val _ = emit "eq_shape_IMP_domain_typed" "eq_shape_IMP_domain";
val _ = emit "subspt_delete_typed" "subspt_delete";
val _ = emit "range_insert_2_typed" "range_insert_2";
val _ = emit "wf_nat_set_from_list_typed" "wf_nat_set_from_list";
val _ = emit "domain_nat_set_from_list_typed" "domain_nat_set_from_list";
val _ = emit "PERM_MAP_BIJ_typed" "PERM_MAP_BIJ";
val _ = emit "FDOM_FLOOKUP_typed" "FDOM_FLOOKUP";
val _ = emit "lookup_fromList2_typed" "lookup_fromList2";
val _ = emit "fromList2_value_typed" "fromList2_value";
val _ = emit "size_fromAList_typed" "size_fromAList";
val _ = emit "NOT_MEM_FLOOKUP_ZIP_typed" "NOT_MEM_FLOOKUP_ZIP";
val _ = emit "splitlines_nil_typed" "splitlines_nil";
val _ = emit "insert_atI_insert_atI_typed" "insert_atI_insert_atI";
val _ = emit "v2w_sing_typed" "v2w_sing";
val _ = emit "v2w_32_F_typed" "v2w_32_F";
val _ = emit "v2w_32_T_typed" "v2w_32_T";
val _ = emit "FUPDATE_LIST_alist_to_fmap_typed" "FUPDATE_LIST_alist_to_fmap";
val _ = emit "ALL_DISTINCT_alist_to_fmap_REVERSE_typed" "ALL_DISTINCT_alist_to_fmap_REVERSE";
val _ = emit "DISTINCT_FUPDATE_LIST_UNION_typed" "DISTINCT_FUPDATE_LIST_UNION";
val _ = emit "fevery_to_drestrict_typed" "fevery_to_drestrict";
val _ = emit "FST_UNZIP_MAPi_typed" "FST_UNZIP_MAPi";
val _ = emit "SND_UNZIP_MAPi_typed" "SND_UNZIP_MAPi";
val _ = emit "ALL_DISTINCT_MAP_FST_enumerate_typed" "ALL_DISTINCT_MAP_FST_enumerate";
val _ = emit "ORD_eq_0_typed" "ORD_eq_0";
val _ = emit "CHR_w2n_n2w_ORD_typed" "CHR_w2n_n2w_ORD";
val _ = emit "n2w_ORD_CHR_w2n_typed" "n2w_ORD_CHR_w2n";
val _ = emit "TAKE_DROP_SUBLIST_typed" "TAKE_DROP_SUBLIST";
val _ = emit "CHR_w2n_n2w_ORD_simp_typed" "CHR_w2n_n2w_ORD_simp";
val _ = emit "n2w_ORD_CHR_w2n_simp_typed" "n2w_ORD_CHR_w2n_simp";
val _ = emit "MAX_LIST_intro_typed" "MAX_LIST_intro";
val _ = emit "LOG2_TIMES2_1_typed" "LOG2_TIMES2_1";
val _ = emit "BIT_11_typed" "BIT_11";
val _ = emit "BIT_11_2_typed" "BIT_11_2";
val _ = emit "C_BIT_11_typed" "C_BIT_11";
val _ = emit "INJ_FAPPLY_FUPDATE_typed" "INJ_FAPPLY_FUPDATE";
val _ = emit "BIJ_FLOOKUP_MAP_KEYS_typed" "BIJ_FLOOKUP_MAP_KEYS";
val _ = emit "TOKENS_START_typed" "TOKENS_START";
val _ = emit "TOKENS_END_typed" "TOKENS_END";
val _ = emit "IN_all_words_typed" "IN_all_words";
val _ = emit "read_bytearray_IMP_mem_SOME_typed" "read_bytearray_IMP_mem_SOME";
val _ = emit "read_bytearray_no_wrap_typed" "read_bytearray_no_wrap";
val _ = emit "inter_union_empty_typed" "inter_union_empty";
val _ = emit "inter_insert_empty_typed" "inter_insert_empty";
val _ = show_term "DIV_EQ_DIV_IMP_typed"
  (Parse.Term `!n n' d. 0 < d /\ n <> n' /\ (n DIV d * d = n' DIV d * d) ==>
     n MOD d <> n' MOD d`);
val _ = show_term "EVERY_NOT_IMP_typed"
  (Parse.Term `!ls a. EVERY ($~ o (\x. x = a)) ls ==> (LIST_ELEM_COUNT a ls = 0)`);
val _ = show_term "LIST_ELEM_COUNT_CONS_typed"
  (Parse.Term `!h t a. LIST_ELEM_COUNT a (h::t) =
     LIST_ELEM_COUNT a [h] + LIST_ELEM_COUNT a t`);
(* The label contains a single quote, so it is not listed in regenerate.sh's
   label contract; the sweep still resolves it by the <hol_name>_typed label. *)
(* The label contains a single quote, so it is not listed in regenerate.sh's
   label contract; the sweep still resolves it by the <hol_name>_typed label. *)
val _ = show_term "FRONT_APPEND'_typed"
  (Parse.Term `!l h a b t. l = h ++ [a; b] ++ t ==>
     FRONT l = h ++ FRONT([a; b] ++ t)`);
val _ = emitIn "MOD_MULT_MOD_typed" "arithmetic" "MOD_MULT_MOD";
val _ = emitIn "DIV_MOD_MOD_DIV_typed" "arithmetic" "DIV_MOD_MOD_DIV";
val _ = emit "PERM_ZIP_typed" "PERM_ZIP";
val _ = emit "spt_eq_typed" "spt_eq";

(* `NOT_w2w_bit` is `[local]`, so its statement is replayed from source text. *)
val _ = show_term "NOT_w2w_bit_typed"
  (Parse.Term `!(w:word8) (i:num). 8 <= i /\ i < dimindex (:'b) ==>
     ~((w2w:word8->'b word) w ' i)`);

(* `byte_index_LESS_IMP` is `[local]`, so its statement is replayed from source. *)
val _ = show_term "byte_index_LESS_IMP_typed"
  (Parse.Term `!(a:'a word) be (a':'a word) (i:num).
     (dimindex (:'a) = 32 \/ dimindex (:'a) = 64) /\
     byte_index a be < byte_index a' be /\ i < 8 ==>
     byte_index a be + i < byte_index a' be /\
     byte_index a be <= i + byte_index a' be /\
     byte_index a be + 8 <= i + byte_index a' be /\
     i + byte_index a' be < byte_index a be + dimindex (:α)`);

(* `EVEN_fromList2_lemma` is `[local]`, so its statement is replayed from source. *)
val _ = show_term "EVEN_fromList2_lemma_typed"
  (Parse.Term `!l n t. EVEN n /\ (!x. x IN domain t ==> EVEN x) ==>
     !x. x IN domain (SND (FOLDL (λ(i,t) a. (i + 2, insert i a t)) (n,t) l)) ==> EVEN x`);
val _ = emit "byte_align_IN_IMP_IN_range_typed" "byte_align_IN_IMP_IN_range";
val _ = emit "find_index_in_FILTER_ZIP_EQ_typed" "find_index_in_FILTER_ZIP_EQ";
val _ = emit "BAG_ALL_DISTINCT_FOLDR_BAG_UNION_typed" "BAG_ALL_DISTINCT_FOLDR_BAG_UNION";
val _ = emit "ALL_DISTINCT_PERM_ALOOKUP_ZIP_typed" "ALL_DISTINCT_PERM_ALOOKUP_ZIP";

(* `[local]` theorems are not exported by the theory DB; parse their statements
   from the pinned source text. *)
val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => raise Fail "CAKEML is required";

val source_text =
  let val stream = TextIO.openIn (OS.Path.concat (source_cake, "misc/miscScript.sml"))
      val text = TextIO.inputAll stream
  in TextIO.closeIn stream; text end;

val source_lines = String.fields (fn c => c = #"\n") source_text;

fun strip_leading s =
  Substring.string (Substring.dropl (fn c => c = #" " orelse c = #"\t")
    (Substring.full s));

fun statement_of name =
  let
    fun isHead kw l =
      let val l' = strip_leading l
      in String.isPrefix kw l' andalso
         let val rest = strip_leading (String.extract (l', String.size kw, NONE))
         in String.isPrefix name rest andalso
            (String.size rest = String.size name orelse
             let val c = String.sub (rest, String.size name)
             in not (Char.isAlphaNum c) andalso c <> #"_" end)
         end
      end
    fun scan [] = raise Fail ("missing declaration " ^ name)
      | scan (l :: rest) =
          if isHead "Theorem" l then ("Proof", rest)
          else if isHead "Definition" l then ("End", rest)
          else scan rest
    val (stop, body) = scan source_lines
    fun take [] = []
      | take (l :: rest) =
          if String.isPrefix stop (strip_leading l) then [] else l :: take rest
    val stmt = String.concatWith "\n" (take body)
  in
    if String.size stmt = 0 then raise Fail ("empty statement " ^ name)
    else Parse.Term [QUOTE stmt]
  end;

fun capture label name =
  (print (label ^ "="); print_term (statement_of name); print "\n");

val _ = capture "FRONT_COUNT_IMP_source_statement_typed" "FRONT_COUNT_IMP";
val _ = emit "SUM_MAP_COUNT_LIST_typed" "SUM_MAP_COUNT_LIST";
val _ = emit "SUBMAP_mono_FUPDATE_LIST_typed" "SUBMAP_mono_FUPDATE_LIST";
