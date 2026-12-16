(* Typed captures for the empty-tree laws of sptreeScript.sml. *)
load "sptreeTheory";
open HolKernel Parse boolLib bossLib sptreeTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "sptree", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in sptree>\n");

val _ = emit "sptree_wf_LN_typed" "wf_LN";
val _ = emit "sptree_inter_LN_typed" "inter_LN";
val _ = emit "sptree_union_LN_typed" "union_LN";
val _ = emit "sptree_subspt_refl_typed" "subspt_refl";
val _ = emit "sptree_subspt_LN_typed" "subspt_LN";
val _ = emit "sptree_map_LN_typed" "map_LN";
val _ = emit "sptree_size_zero_empty_typed" "size_zero_empty";
val _ = emit "sptree_size_map_typed" "size_map";
val _ = emit "sptree_size_mapi_typed" "size_mapi";
val _ = emit "sptree_map_map_o_typed" "map_map_o";
val _ = emit "sptree_map_map_K_typed" "map_map_K";
val _ = emit "sptree_domain_sing_typed" "domain_sing";
val _ = emit "sptree_isEmpty_union_typed" "isEmpty_union";
val _ = emit "sptree_lookup_map_K_typed" "lookup_map_K";
val _ = emit "sptree_lookup_mk_BN_typed" "lookup_mk_BN";
val _ = emit "sptree_lookup_fromList_outside_typed" "lookup_fromList_outside";
val _ = emit "sptree_lookup_insert1_typed" "lookup_insert1";
val _ = emit "sptree_lookup_insert_typed" "lookup_insert";
val _ = emit "sptree_domain_mapi_typed" "domain_mapi";
val _ = emit "sptree_size_fromList_typed" "size_fromList";
val _ = emit "sptree_wf_fromList_typed" "wf_fromList";
val _ = emit "sptree_subspt_domain_typed" "subspt_domain";
val _ = emit "sptree_num_set_domain_eq_typed" "num_set_domain_eq";
val _ = emit "sptree_insert_shadow_typed" "insert_shadow";
val _ = emit "sptree_insert_swap_typed" "insert_swap";
val _ = emit "sptree_insert_insert_typed" "insert_insert";
val _ = emit "sptree_lookup_fromAList_toAList_typed" "lookup_fromAList_toAList";
val _ = emit "sptree_mapi_fromList_typed" "mapi_fromList";
val _ = emit "sptree_list_to_num_set_def_typed" "list_to_num_set_def";
val _ = emit "sptree_domain_list_to_num_set_typed" "domain_list_to_num_set";
val _ = emit "sptree_wf_list_to_num_set_typed" "wf_list_to_num_set";
val _ = emit "sptree_inter_eq_iff_typed" "inter_eq";
val _ = emit "sptree_inter_assoc_typed" "inter_assoc";
val _ = emit "sptree_domain_eq_typed" "domain_eq";
val _ = emit "sptree_union_disjoint_sym_typed" "union_disjoint_sym";
val _ = emit "sptree_size_domain_typed" "size_domain";
val _ = emit "sptree_size_list_to_num_set_typed" "size_list_to_num_set";
val _ = emit "sptree_difference_sub_typed" "difference_sub";
val _ = emit "sptree_IMP_size_LESS_size_typed" "IMP_size_LESS_size";
val _ = emit "sptree_size_diff_less_typed" "size_diff_less";
val _ = emit "sptree_lookup_delete_typed" "lookup_delete";
val _ = emit "sptree_domain_delete_typed" "domain_delete";
val _ = emit "sptree_size_delete_typed" "size_delete";
val _ = emit "sptree_FINITE_domain_typed" "FINITE_domain";
val _ = emit "sptree_domain_mk_wf_typed" "domain_mk_wf";
val _ = emit "sptree_mk_wf_eq_typed" "mk_wf_eq";
val _ = emit "sptree_wf_mk_id_typed" "wf_mk_id";
val _ = emit "sptree_union_mk_wf_typed" "union_mk_wf";
val _ = emit "sptree_inter_mk_wf_typed" "inter_mk_wf";
val _ = emit "sptree_insert_mk_wf_typed" "insert_mk_wf";
val _ = emit "sptree_delete_mk_wf_typed" "delete_mk_wf";
val _ = emit "sptree_lookup_list_to_num_set_typed" "lookup_list_to_num_set";
val _ = emit "sptree_list_to_num_set_append_typed" "list_to_num_set_append";
