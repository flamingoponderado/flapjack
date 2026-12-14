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

val _ = emit "foldli_aux_def_typed" "foldli_aux_def";
val _ = emit "foldli_def_typed" "foldli_def";
val _ = emit "foldli_thm_typed" "foldli_thm";
val _ = emit "foldl_aux_def_typed" "foldl_aux_def";
val _ = emit "foldl_def_typed" "foldl_def";
val _ = emit "foldl_thm_typed" "foldl_thm";
val _ = emit "foldri_aux_def_typed" "foldri_aux_def";
val _ = emit "foldri_def_typed" "foldri_def";
val _ = emit "foldri_thm_typed" "foldri_thm";
val _ = emit "foldr_aux_def_typed" "foldr_aux_def";
val _ = emit "foldr_def_typed" "foldr_def";
val _ = emit "foldr_thm_typed" "foldr_thm";
val _ = emit "findi_aux_def_typed" "findi_aux_def";
val _ = emit "findi_def_typed" "findi_def";
val _ = emit "find_aux_def_typed" "find_aux_def";
val _ = emit "find_def_typed" "find_def";
val _ = emit "find_thm_typed" "find_thm";
val _ = emit "exists_aux_def_typed" "exists_aux_def";
val _ = emit "exists_def_typed" "exists_def";
val _ = emit "exists_thm_typed" "exists_thm";
val _ = emit "all_aux_def_typed" "all_aux_def";
val _ = emit "all_def_typed" "all_def";
val _ = emit "all_thm_typed" "all_thm";
val _ = emit "collate_aux_def_typed" "collate_aux_def";
val _ = emit "collate_def_typed" "collate_def";
val _ = emit "collate_thm_typed" "collate_thm";

fun show_term label name tm = (print (label ^ "="); print_term tm; print "\n");

(* Literal source replays of the [local] theorems; the theory DB does not
   export them.  The second argument records the HOL name for the sweep. *)
val _ = show_term "less_than_length_thm_typed" "less_than_length_thm"
  (Parse.Term `!xs n. n < LENGTH xs ==> ?ys z zs. (xs = ys ++ z::zs) /\ (LENGTH ys = n)`);
val _ = show_term "foldli_aux_thm_typed" "foldli_aux_thm"
  (Parse.Term `!f e vec n len. (n + len = length vec) ==>
    (foldli_aux f e vec n len = mllist$foldli_aux f e n (DROP n (toList vec)))`);
val _ = show_term "foldl_aux_thm_typed" "foldl_aux_thm"
  (Parse.Term `!f e vec x len. (x + len = length vec) ==>
    (foldl_aux f e vec x len = FOLDL f e (DROP x (toList vec)))`);
val _ = show_term "foldri_aux_thm_typed" "foldri_aux_thm"
  (Parse.Term `!f e vec len. len <= length vec ==>
    (foldri_aux f e vec len = FOLDRi f e (TAKE len (toList vec)))`);
val _ = show_term "foldr_aux_thm_typed" "foldr_aux_thm"
  (Parse.Term `!f e vec len. len <= length vec ==>
    (foldr_aux f e vec len = FOLDR f e (TAKE len (toList vec)))`);
val _ = show_term "find_aux_thm_typed" "find_aux_thm"
  (Parse.Term `!f vec n len. (n + len = length vec) ==>
    (find_aux f vec n len = FIND f (DROP n (toList vec)))`);
val _ = show_term "exists_aux_thm_typed" "exists_aux_thm"
  (Parse.Term `!f vec n len. n + len = length vec ==>
    exists_aux f vec n len = EXISTS f (DROP n (toList vec))`);
val _ = show_term "all_aux_thm_typed" "all_aux_thm"
  (Parse.Term `!f vec n len. n + len = length vec ==>
    all_aux f vec n len = EVERY f (DROP n (toList vec))`);
val _ = show_term "collate_aux_less_thm_typed" "collate_aux_less_thm"
  (Parse.Term `!f vec1 vec2 n len.
    n + len = length vec1 /\ length vec1 < length vec2 ==>
    collate_aux f vec1 vec2 n Less len =
    mllist$collate f (DROP n (toList vec1)) (DROP n (toList vec2))`);
val _ = show_term "collate_aux_equal_thm_typed" "collate_aux_equal_thm"
  (Parse.Term `!f vec1 vec2 n len.
    n + len = length vec2 /\ length vec1 = length vec2 ==>
    collate_aux f vec1 vec2 n Equal len =
    mllist$collate f (DROP n (toList vec1)) (DROP n (toList vec2))`);
val _ = show_term "collate_aux_greater_thm_typed" "collate_aux_greater_thm"
  (Parse.Term `!f vec1 vec2 n len.
    n + len = length vec2 /\ length vec2 < length vec1 ==>
    collate_aux f vec1 vec2 n Greater len =
    mllist$collate f (DROP n (toList vec1)) (DROP n (toList vec2))`);
