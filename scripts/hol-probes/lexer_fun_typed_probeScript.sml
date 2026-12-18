load "lexer_funTheory";
open HolKernel Parse boolLib bossLib lexer_funTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun lookup_any name =
  let
    val thys = ["lexer_fun"]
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

val _ = emit_exported "mkCharS_typed" "mkCharS_def";
val _ = emit_exported "read_while_typed" "read_while_def";
val _ = emit_exported "read_while_thm_typed" "read_while_thm";
val _ = emit_exported "is_single_char_symbol_typed" "is_single_char_symbol_def";
val _ = emit_exported "isSymbol_typed" "isSymbol_def";
val _ = emit_exported "read_char_as_3digits_typed" "read_char_as_3digits_def";
val _ = emit_exported "read_char_as_3digits_reduces_typed" "read_char_as_3digits_reduces";
val _ = emit_exported "read_string_typed" "read_string_def";
val _ = emit_exported "read_string_thm_typed" "read_string_thm";
val _ = emit_exported "skip_comment_typed" "skip_comment_def";
val _ = emit_exported "skip_comment_thm_typed" "skip_comment_thm";
val _ = emit_exported "read_FFIcall_typed" "read_FFIcall_def";
val _ = emit_exported "read_FFIcall_reduces_typed" "read_FFIcall_reduces_input";
val _ = emit_exported "read_REPLcommand_typed" "read_REPLcommand_def";
val _ = emit_exported "read_REPLcommand_reduces_typed" "read_REPLcommand_reduces_input";
val _ = emit_exported "isAlphaNumPrime_typed" "isAlphaNumPrime_def";
val _ = emit_exported "read_Ident_ret_typed" "read_Ident_ret_def";
val _ = emit_exported "read_Ident_typed" "read_Ident_def";
val _ = emit_exported "next_sym_typed" "next_sym_def";
val _ = emit_exported "read_while_EMPTY_typed" "read_while_EMPTY";
val _ = emit_exported "init_loc_typed" "init_loc_def";
val _ = emit_exported "processIdent_typed" "processIdent_def";
val _ = emit_exported "next_token_typed" "next_token_def";
val _ = emit_exported "toplevel_semi_dex_typed" "toplevel_semi_dex_def";
val _ = emit_exported "split_top_level_semi_typed" "split_top_level_semi_def";
val _ = emit_exported "read_Ident_LESS_typed" "read_Ident_LESS";
val _ = emit_exported "next_sym_LESS_typed" "next_sym_LESS";
val _ = emit_exported "next_token_LESS_typed" "next_token_LESS";
val _ = emit_exported "lexer_fun_aux_typed" "lexer_fun_aux_def";
val _ = emit_exported "lexer_fun_typed" "lexer_fun_def";
