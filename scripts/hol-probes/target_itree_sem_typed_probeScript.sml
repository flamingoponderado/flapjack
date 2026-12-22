(* Typed source declarations for target_itreeSem. *)
load "preamble";
load "target_itreeSemTheory";
open HolKernel Parse boolLib bossLib;
open preamble target_itreeSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="target_itreeSem",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by target_itreeSem")
  | SOME (th,_) => show label th;

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype of target_itreeSem")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = let val c = Term.prim_mk_const {Thy="target_itreeSem", Name="Termination"} in
  (print ("result_typed=");
   print (String.concatWith "; " (map (fn con =>
     let val (n,t) = dest_const con in n ^ ":" ^ type_to_string t end)
     (TypeBase.constructors_of (type_of c))));
   print "\n") end;
val _ = emit "eval_to_def_typed" "eval_to_def";
val _ = emit "eval_def_typed" "eval_def";
val _ = emit "machine_sem_itree_def_typed" "machine_sem_itree_def";
