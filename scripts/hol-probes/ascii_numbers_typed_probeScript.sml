load "numposrepTheory"; load "ASCIInumbersTheory"; load "stringTheory";
open HolKernel Parse boolLib bossLib numposrepTheory ASCIInumbersTheory stringTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun lookup_any name =
  let
    val thys = ["numposrep", "ASCIInumbers", "string"]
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

val _ = emit_exported "l2n_typed" "l2n_def";
val _ = emit_exported "s2n_typed" "s2n_def";
val _ = emit_exported "unhex_typed" "UNHEX";
val _ = emit_exported "num_from_dec_string_typed" "num_from_dec_string_def";
val _ = emit_exported "num_from_hex_string_typed" "num_from_hex_string_def";
val _ = emit_exported "isDigit_typed" "isDigit_def";
val _ = emit_exported "isHexDigit_typed" "isHexDigit_def";
val _ = emit_exported "isAlphaNum_typed" "isAlphaNum_def";
val _ = emit_exported "isSpace_typed" "isSpace_def";
