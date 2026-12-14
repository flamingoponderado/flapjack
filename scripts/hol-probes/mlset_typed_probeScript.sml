(* Typed source declarations for mlset (task 273). *)
load "preamble";
load "mlsetTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlsetTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun dt label name arities =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first arities of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy="mlset",Name=name} of
    NONE => raise Fail (label ^ " is not exported by mlset")
  | SOME (th,_) => show label th;

val _ = dt "mlset_typed" "mlset" [1];
val _ = emit "empty_def_typed" "empty_def";
val _ = emit "singleton_def_typed" "singleton_def";
val _ = emit "member_def_typed" "member_def";
val _ = emit "insert_def_typed" "insert_def";
val _ = emit "delete_def_typed" "delete_def";
val _ = emit "union_def_typed" "union_def";
val _ = emit "all_def_typed" "all_def";
val _ = emit "exists_def_typed" "exists_def";
val _ = emit "translate_def_typed" "translate_def";
val _ = emit "map_def_typed" "map_def";
val _ = emit "filter_def_typed" "filter_def";
val _ = emit "fromList_def_typed" "fromList_def";
val _ = emit "null_def_typed" "null_def";
val _ = emit "size_def_typed" "size_def";
val _ = emit "toList_def_typed" "toList_def";
val _ = emit "fold_def_typed" "fold_def";
