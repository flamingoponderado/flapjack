(* Typed source declarations for lexer_impl (task 273).

   unhex_alt_def (:166), num_from_dec_string_alt_def (:170) and
   num_from_hex_string_alt_def (:173) are the small decoder helpers ported as
   unhexAlt, numFromDecStringAlt and numFromHexStringAlt.
*)
load "preamble";
load "lexer_implTheory";
open HolKernel Parse boolLib bossLib;
open preamble lexer_implTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="lexer_impl",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by lexer_impl")
  | SOME (th,_) => show label th;

val _ = emit "unhex_alt_def_typed" "unhex_alt_def";
val _ = emit "num_from_dec_string_alt_def_typed" "num_from_dec_string_alt_def";
val _ = emit "num_from_hex_string_alt_def_typed" "num_from_hex_string_alt_def";
val _ = emit "lex_until_toplevel_semicolon_tokens_def_typed"
  "lex_until_toplevel_semicolon_tokens_def";
val _ = emit "lex_impl_all_tokens_def_typed" "lex_impl_all_tokens_def";
val _ = emit "lex_aux_def_typed" "lex_aux_def";
val _ = emit "lex_until_toplevel_semicolon_def_typed"
  "lex_until_toplevel_semicolon_def";
val _ = emit "lex_until_toplevel_semicolon_LESS_typed"
  "lex_until_toplevel_semicolon_LESS";
val _ = emit "lex_impl_all_def_typed" "lex_impl_all_def";
val _ = emit "lex_aux_alt_def_typed" "lex_aux_alt_def";
val _ = emit "lex_until_top_semicolon_alt_def_typed"
  "lex_until_top_semicolon_alt_def";
val _ = emit "token_of_sym_loc_def_typed" "token_of_sym_loc_def";
val _ = emit "lex_until_top_semicolon_alt_LESS_typed"
  "lex_until_top_semicolon_alt_LESS";

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

(* `lex_aux_alt_thm` is a plain ML `val` (Q.prove, not a Theorem), so it is not
   in lexer_implTheory's database; replay the statement HOL binds after its
   `Q.SPECL [`[]`,`0`] |> SIMP_RULE std_ss [MAP]` specialisation. *)
val _ = show_term "lex_aux_alt_thm_typed"
  (Parse.Term `!input l.
      case lex_aux_alt [] 0 input l of
      | NONE => (lex_aux [] 0 input l = NONE)
      | SOME (ts, rest) =>
          (lex_aux [] 0 input l = SOME (MAP token_of_sym_loc ts, rest))`);

val _ = emit "lex_until_top_semicolon_alt_thm_typed"
  "lex_until_top_semicolon_alt_thm";

val _ = emit "next_sym_alt_def_typed" "next_sym_alt_def";

val _ = emit "next_sym_eq_typed" "next_sym_eq";

val _ = emit "lexer_correct_typed" "lexer_correct";
