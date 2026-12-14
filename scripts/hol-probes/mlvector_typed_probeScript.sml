(* Typed source declarations for mlvector (task 273). *)
load "preamble";
load "mlvectorTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlvectorTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="mlvector",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by mlvector")
  | SOME (th,_) => show label th;

val _ = emit "sub_def_typed" "sub_def";
val _ = emit "length_def_typed" "length_def";
val _ = emit "tabulate_def_typed" "tabulate_def";
val _ = emit "toList_aux_def_typed" "toList_aux_def";
val _ = emit "toList_def_typed" "toList_def";
val _ = emit "toList_thm_typed" "toList_thm";
val _ = emit "length_toList_typed" "length_toList";
val _ = emit "toList_11_typed" "toList_11";
val _ = emit "EL_toList_typed" "EL_toList";
val _ = emit "toList_fromList_typed" "toList_fromList";
val _ = emit "update_def_typed" "update_def";
val _ = emit "update_thm_typed" "update_thm";
val _ = emit "concat_def_typed" "concat_def";
val _ = emit "map_def_typed" "map_def";
val _ = emit "mapi_def_typed" "mapi_def";

(* Literal source replays of mlvectorScript.sml:103 and :36; the definition
   `fromList_def` comes from regexp_compiler and is not re-exported, and
   `toList_aux_thm` is [local]. *)
val _ = (print "fromList_def_typed=";
  print_term (Parse.Term `!l. fromList l = Vector l`); print "\n");
val _ = (print "toList_aux_thm_typed=";
  print_term (Parse.Term `!vec n. toList_aux vec n =
    case vec of Vector vs => DROP n vs`); print "\n");
