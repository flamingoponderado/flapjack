(* Typed captures for mlmap fromList_def, isSubmapBy_def, isSubmap_def,
   compare_def and map_ok_def (cakeml/basis/pure/mlmapScript.sml). *)
load "mlmapTheory";
open HolKernel Parse boolLib bossLib mlmapTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "mlmap", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in mlmap>\n");

val _ = emit "mlmap_fromList_def_typed" "fromList_def";
val _ = emit "mlmap_isSubmapBy_def_typed" "isSubmapBy_def";
val _ = emit "mlmap_isSubmap_def_typed" "isSubmap_def";
val _ = emit "mlmap_compare_def_typed" "compare_def";
val _ = emit "mlmap_map_ok_def_typed" "map_ok_def";
val _ = emit "mlmap_to_fmap_def_typed" "to_fmap_def";
val _ = emit "mlmap_MAP_KEYS_sing_set_typed" "MAP_KEYS_sing_set";
val _ = emit "mlmap_MAP_KEYS_sing_set_UPDATE_typed" "MAP_KEYS_sing_set_UPDATE";
val _ = emit "mlmap_MAP_KEYS_sing_set_DOMSUB_typed" "MAP_KEYS_sing_set_DOMSUB";
val _ = emit "mlmap_MAP_KEYS_sing_set_FUNION_typed" "MAP_KEYS_sing_set_FUNION";
val _ = emit "mlmap_lookup_insert_typed" "lookup_insert";
val _ = emit "mlmap_TotOrd_key_set_typed" "TotOrd_key_set";
val _ = emit "mlmap_to_fmap_thm_typed" "to_fmap_thm";
val _ = emit "mlmap_empty_thm_typed" "empty_thm";
val _ = emit "mlmap_insert_thm_typed" "insert_thm";
val _ = emit "mlmap_lookup_thm_typed" "lookup_thm";
val _ = emit "mlmap_unionWith_lemma_typed" "unionWith_lemma";
val _ = emit "mlmap_filter_lemma_typed" "filter_lemma";
val _ = emit "mlmap_size_thm_typed" "size_thm";
