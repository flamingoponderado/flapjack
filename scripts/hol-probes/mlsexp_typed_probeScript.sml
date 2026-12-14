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
val _ = emit "lex_aux_length_typed" "lex_aux_length";
val _ = emit "lex_IMP_LENGTH_LESS_typed" "lex_IMP_LENGTH_LESS";
