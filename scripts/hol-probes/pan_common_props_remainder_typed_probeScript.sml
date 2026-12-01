load "pan_commonPropsTheory"; load "sptreeTheory";
open HolKernel Parse boolLib bossLib pan_commonPropsTheory sptreeTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun lookup_any name =
  let
    val thys = ["pan_commonProps", "sptree"]
    fun step (t, acc) =
      case acc of
        SOME _ => acc
      | NONE => (case DB.lookup {Thy = t, Name = name} of
                   SOME (th, _) => SOME th
                 | NONE => NONE)
  in
    List.foldl step NONE thys
  end;

fun emit_exported label name =
  case lookup_any name of
    NONE => raise Fail ("missing export " ^ name)
  | SOME th => emit label th;

val _ = emit_exported "map_flookup_fupdate_zip_not_mem_typed" "map_flookup_fupdate_zip_not_mem";
val _ = emit_exported "lookup_some_el_typed" "lookup_some_el";
