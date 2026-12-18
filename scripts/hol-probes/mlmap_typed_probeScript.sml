(* Typed captures for CakeML's mlmap wrapper over balanced_map (task 273). *)
load "mlmapTheory";
open HolKernel Parse boolLib bossLib;
open mlmapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

fun emit_exported label name =
  case DB.lookup {Thy="mlmap",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = dt_label "map_typed" "map";
val _ = emit_exported "lookup_def_typed" "lookup_def";
val _ = emit_exported "insert_def_typed" "insert_def";
val _ = emit_exported "delete_def_typed" "delete_def";
val _ = emit_exported "null_def_typed" "null_def";
val _ = emit_exported "size_def_typed" "size_def";
val _ = emit_exported "empty_def_typed" "empty_def";
val _ = emit_exported "union_def_typed" "union_def";
val _ = emit_exported "unionWith_def_typed" "unionWith_def";
val _ = emit_exported "unionWithKey_def_typed" "unionWithKey_def";
val _ = emit_exported "foldrWithKey_def_typed" "foldrWithKey_def";
val _ = emit_exported "filter_def_typed" "filter_def";
val _ = emit_exported "filterWithKey_def_typed" "filterWithKey_def";
val _ = emit_exported "map_def_typed" "map_def";
val _ = emit_exported "mapWithKey_def_typed" "mapWithKey_def";
val _ = emit_exported "toAscList_def_typed" "toAscList_def";
val _ = emit_exported "all_def_typed" "all_def";
val _ = emit_exported "exists_def_typed" "exists_def";
val _ = emit_exported "member_def_typed" "member_def";
val _ = emit_exported "singleton_def_typed" "singleton_def";
val _ = emit_exported "cmp_of_def_typed" "cmp_of_def";
val _ = emit_exported "cmp_of_insert_typed" "cmp_of_insert";
val _ = emit_exported "cmp_of_delete_typed" "cmp_of_delete";
val _ = emit_exported "cmp_of_empty_typed" "cmp_of_empty";
