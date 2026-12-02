(* Typed source declarations for clos_known (task 273).

   val_approx (:267) and globalOpt (:434) are the two datatypes ported as
   ValApprox (already in Config.lean) and GlobalOpt; isGlobal_def (:438) and
   gO_destApx_def (:455) are the two small functions ported as isGlobal and
   gODestApx.
*)
load "preamble";
load "clos_knownTheory";
open HolKernel Parse boolLib bossLib;
open preamble clos_knownTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="clos_known",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by clos_known")
  | SOME (th,_) => show label th;

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype of clos_known")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = dt_label "val_approx_typed" "val_approx";
val _ = dt_label "globalOpt_typed" "globalOpt";
val _ = emit "isGlobal_def_typed" "isGlobal_def";
val _ = emit "gO_destApx_def_typed" "gO_destApx_def";
val _ = emit "merge_tup_def_typed" "merge_tup_def";
val _ = emit "merge_alt_typed" "merge_alt";
val _ = emit "isGlobal_pmatch_typed" "isGlobal_pmatch";
val _ = emit "known_op_pmatch_typed" "known_op_pmatch";
