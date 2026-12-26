(* Typed captures for the backend_passes declarations used by TargetAll. *)
load "preamble";
load "backend_passesTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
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
    fun first [] = NONE | first (n :: ns) =
      case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0, 1, 2, 3, 4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; "
          (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = dt_label "any_prog_typed" "any_prog";
val _ = emit "word_internal_all_def_typed" backend_passesTheory.word_internal_all_def;
val _ = emit "from_lab_all_def_typed" backend_passesTheory.from_lab_all_def;
val _ = emit "from_lab_thm_typed" backend_passesTheory.from_lab_thm;
val _ = emit "from_stack_all_def_typed" backend_passesTheory.from_stack_all_def;
val _ = emit "from_stack_thm_typed" backend_passesTheory.from_stack_thm;
val _ = emit "from_word_all_def_typed" backend_passesTheory.from_word_all_def;
val _ = emit "from_word_thm_typed" backend_passesTheory.from_word_thm;
val _ = emit "from_word_0_all_def_typed" backend_passesTheory.from_word_0_all_def;
val _ = emit "from_word_0_thm_typed" backend_passesTheory.from_word_0_thm;
val _ = emit "any_prog_pp_def_typed" backend_passesTheory.any_prog_pp_def;
val _ = emit "pp_with_title_def_typed" backend_passesTheory.pp_with_title_def;
