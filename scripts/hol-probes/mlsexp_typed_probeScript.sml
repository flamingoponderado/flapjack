(* Typed source declarations for mlsexp (task 273): carriers, lexer and parser. *)
load "preamble";
load "mlsexpTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlsexpTheory;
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
  case DB.lookup {Thy="mlsexp",Name=name} of
    NONE => raise Fail (label ^ " is not exported by mlsexp")
  | SOME (th,_) => show label th;

val _ = dt "sexp_typed" "sexp" [0];
val _ = dt "token_typed" "token" [0];
val _ = emit "read_string_aux_def_typed" "read_string_aux_def";
val _ = emit "read_string_def_typed" "read_string_def";
val _ = emit "read_string_aux_length_typed" "read_string_aux_length";
val _ = emit "read_string_length_typed" "read_string_length";
val _ = emit "read_symbol_def_typed" "read_symbol_def";
val _ = emit "read_symbol_length_typed" "read_symbol_length";
val _ = emit "lex_aux_def_typed" "lex_aux_def";
val _ = emit "lex_def_typed" "lex_def";
val _ = emit "parse_aux_def_typed" "parse_aux_def";
val _ = emit "parse_def_typed" "parse_def";
val _ = emit "fromString_def_typed" "fromString_def";
val _ = emit "parse_space_typed" "parse_space";
val _ = emit "parse_IMP_LENGTH_LESS_typed" "parse_IMP_LENGTH_LESS";
val _ = emit "lex_aux_length_typed" "lex_aux_length";
val _ = emit "lex_IMP_LENGTH_LESS_typed" "lex_IMP_LENGTH_LESS";
val _ = dt "str_tree_typed" "str_tree" [0];
val _ = dt "pretty_typed" "pretty" [0];
val _ = emit "newlines_def_typed" "newlines_def";
val _ = emit "v2pretty_def_typed" "v2pretty_def";
val _ = emit "get_size_def_typed" "get_size_def";
val _ = emit "get_next_size_def_typed" "get_next_size_def";
val _ = emit "annotate_def_typed" "annotate_def";
val _ = emit "remove_all_def_typed" "remove_all_def";
val _ = emit "smart_remove_def_typed" "smart_remove_def";
val _ = emit "flatten_def_typed" "flatten_def";
val _ = emit "str_tree_to_strs_def_typed" "str_tree_to_strs_def";
val _ = emit "is_safe_char_def_typed" "is_safe_char_def";
val _ = emit "str_every_def_typed" "str_every_def";
val _ = emit "make_str_safe_def_typed" "make_str_safe_def";
val _ = emit "sexp2tree_def_typed" "sexp2tree_def";
val _ = emit "sexp_to_app_list_def_typed" "sexp_to_app_list_def";
val _ = emit "sexp_to_string_def_typed" "sexp_to_string_def";
val _ = emit "sexp_to_pretty_string_def_typed" "sexp_to_pretty_string_def";
val _ = emit "to_tokens_def_typed" "to_tokens_def";
val _ = emit "flatten_acc_typed" "flatten_acc";
val _ = emit "lex_aux_spaces_typed" "lex_aux_spaces";
val _ = emit "str_every_thm_typed" "str_every_thm";
val _ = emit "read_symbol_thm_typed" "read_symbol_thm";
val _ = emit "read_string_aux_thm_typed" "read_string_aux_thm";
val _ = emit "lex_aux_make_str_safe_typed" "lex_aux_make_str_safe";
val _ = emit "parse_aux_to_tokens_thm_typed" "parse_aux_to_tokens_thm";
val _ = emit "lex_aux_sexp_to_list_typed" "lex_aux_sexp_to_list";
val _ = emit "lex_aux_sexp2tree_typed" "lex_aux_sexp2tree";
val _ = emit "parse_sexp_to_string_typed" "parse_sexp_to_string";
val _ = emit "parse_sexp_to_pretty_string_typed" "parse_sexp_to_pretty_string";
val _ = emit "fromString_sexp_to_string_typed" "fromString_sexp_to_string";
val _ = emit "fromString_sexp_to_pretty_string_typed" "fromString_sexp_to_pretty_string";
