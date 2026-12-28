(* Typed captures for cakeml/pancake/parser/panLexerScript.sml. *)
load "panLexerTheory";
open HolKernel Parse boolLib bossLib;
open panLexerTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "panLexer", Name = name} of
    SOME (th, _) => show label th
  | NONE => raise Fail ("missing panLexer declaration " ^ name);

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

val _ = dt_label "keyword_typed" "keyword";
val _ = dt_label "token_typed" "token";
val _ = dt_label "atom_typed" "atom";

val _ = emit "isAtom_singleton_def_typed" "isAtom_singleton_def";
val _ = emit "isAtom_begin_group_def_typed" "isAtom_begin_group_def";
val _ = emit "isAtom_in_group_def_typed" "isAtom_in_group_def";
val _ = emit "isAlphaNumOrWild_def_typed" "isAlphaNumOrWild_def";
val _ = emit "isLexErrorT_def_typed" "isLexErrorT_def";
val _ = emit "dest_lexErrorT_def_typed" "dest_lexErrorT_def";
val _ = emit "get_token_def_typed" "get_token_def";
val _ = emit "get_keyword_def_typed" "get_keyword_def";
val _ = emit "token_of_atom_def_typed" "token_of_atom_def";
val _ = emit "read_while_def_typed" "read_while_def";
val _ = emit "read_while_thm_typed" "read_while_thm";
val _ = emit "next_loc_def_typed" "next_loc_def";
val _ = emit "next_line_def_typed" "next_line_def";
val _ = emit "loc_row_def_typed" "loc_row_def";
val _ = emit "skip_comment_def_typed" "skip_comment_def";
val _ = emit "skip_block_comment_def_typed" "skip_block_comment_def";
val _ = emit "unhex_alt_def_typed" "unhex_alt_def";
val _ = emit "num_from_dec_string_alt_def_typed" "num_from_dec_string_alt_def";
val _ = emit "next_atom_def_typed" "next_atom_def";
val _ = emit "next_atom_LESS_typed" "next_atom_LESS";
val _ = emit "next_token_def_typed" "next_token_def";
val _ = emit "next_token_LESS_typed" "next_token_LESS";
val _ = emit "init_loc_def_typed" "init_loc_def";
val _ = emit "pancake_lex_aux_def_typed" "pancake_lex_aux_def";
val _ = emit "pancake_lex_def_typed" "pancake_lex_def";
val _ = emit "safe_pancake_lex_def_typed" "safe_pancake_lex_def";
