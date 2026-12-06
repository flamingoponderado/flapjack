(* Typed source declarations for typeSound (misc/typeSound cluster). *)
load "preamble";
load "typeSoundTheory";
open HolKernel Parse boolLib bossLib;
open preamble typeSoundTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="typeSound",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitThy label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by typeSound")
  | SOME (th,_) => show label th;

val _ = emit "list_rel_flat_typed" "list_rel_flat";
val _ = emit "disjoint_image_typed" "disjoint_image";
val _ = emit "v_unchanged_typed" "v_unchanged";
val _ = emit "check_dup_ctors_thm_typed" "check_dup_ctors_thm";
val _ = emit "do_eq_Boolv_typed" "do_eq_Boolv";
val _ = emit "same_ctor_and_same_tid_typed" "same_ctor_and_same_tid";
val _ = emit "type_v_list_to_v_typed" "type_v_list_to_v";
val _ = emit "type_v_list_to_v_APPEND_typed" "type_v_list_to_v_APPEND";
val _ = emit "prim_canonical_values_thm_typed" "prim_canonical_values_thm";
val _ = emit "store_type_extension_def_typed" "store_type_extension_def";
val _ = emit "store_type_extension_refl_typed" "store_type_extension_refl";
val _ = emit "store_type_extension_weakS_typed" "store_type_extension_weakS";
val _ = emit "store_type_extension_trans_typed" "store_type_extension_trans";
val _ = emitThy "weakS_def_typed" "weakening" "weakS_def";
val _ = emit "type_all_env_extend_typed" "type_all_env_extend";
