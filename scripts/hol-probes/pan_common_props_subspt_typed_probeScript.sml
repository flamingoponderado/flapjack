load "pan_commonPropsTheory";
open HolKernel Parse boolLib bossLib pan_commonPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun lookup_any name =
  let
    val thys = ["pan_commonProps"]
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

val _ = emit_exported "subspt_same_insert_subspt_typed" "subspt_same_insert_subspt";
val _ = emit_exported "subspt_insert_typed" "subspt_insert";
val _ = emit_exported "subspt_right_insert_subspt_typed" "subspt_right_insert_subspt";
val _ = emit_exported "subspt_same_insert_cancel_typed" "subspt_same_insert_cancel";
