(* Typed source declarations for mlprettyprinter (task 273). *)
load "preamble";
load "mlprettyprinterTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlprettyprinterTheory;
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
  case DB.lookup {Thy="mlprettyprinter",Name=name} of
    NONE => raise Fail (label ^ " is not exported by mlprettyprinter")
  | SOME (th,_) => show label th;

fun show_term label name tm = (print (label ^ "="); print_term tm; print "\n");

val _ = dt "pp_data_typed" "pp_data" [0];
val _ = dt "default_type_typed" "default_type" [0];
val _ = emit "pp_token_def_typed" "pp_token_def";
val _ = emit "pp_fun_def_typed" "pp_fun_def";
val _ = emit "pp_unprintable_def_typed" "pp_unprintable_def";
val _ = emit "pp_exn_def_typed" "pp_exn_def";
val _ = emit "app_intersperse_def_typed" "app_intersperse_def";
val _ = emit "pp_contents_def_typed" "pp_contents_def";
val _ = emit "pp_no_parens_def_typed" "pp_no_parens_def";
val _ = emit "app_list_wrap_def_typed" "app_list_wrap_def";
val _ = emit "pp_paren_contents_def_typed" "pp_paren_contents_def";
val _ = emit "pp_paren_tuple_def_typed" "pp_paren_tuple_def";
val _ = emit "pp_spaced_block_def_typed" "pp_spaced_block_def";
val _ = emit "pp_app_block_def_typed" "pp_app_block_def";
val _ = emit "pp_val_eq_def_typed" "pp_val_eq_def";
val _ = emit "pp_val_hidden_type_def_typed" "pp_val_hidden_type_def";
val _ = emit "pp_failure_message_def_typed" "pp_failure_message_def";
val _ = emit "pp_list_def_typed" "pp_list_def";
val _ = emit "pp_unit_def_typed" "pp_unit_def";
val _ = emit "escape_str_app_list_def_typed" "escape_str_app_list_def";
val _ = emit "escape_str_app_list_thm_typed" "escape_str_app_list_thm";
val _ = emit "pp_string_def_typed" "pp_string_def";
val _ = emit "pp_string_thm_typed" "pp_string_thm";
val _ = emit "pp_bool_def_typed" "pp_bool_def";
val _ = emit "pp_app_list_def_typed" "pp_app_list_def";
val _ = emit "pp_pp_data_def_typed" "pp_pp_data_def";
val _ = emit "pp_char_def_typed" "pp_char_def";
val _ = emit "pp_char_thm_typed" "pp_char_thm";
val _ = emit "pp_int_def_typed" "pp_int_def";
val _ = emit "pp_word8_def_typed" "pp_word8_def";
val _ = emit "pp_word64_def_typed" "pp_word64_def";
val _ = emit "pp_array_def_typed" "pp_array_def";
val _ = emit "pp_ref_def_typed" "pp_ref_def";
val _ = emit "pp_word8array_def_typed" "pp_word8array_def";
val _ = emit "pp_vector_def_typed" "pp_vector_def";
val _ = emit "pp_default_type_def_typed" "pp_default_type_def";
val _ = emit "fromRat_def_typed" "fromRat_def";
val _ = emit "fromOption_def_typed" "fromOption_def";

(* Literal source replay of the [local] theorem findi_map_escape; the theory
   DB does not export it.  The second argument records the HOL name for the
   signature sweep. *)
val _ = show_term "findi_map_escape_typed" "findi_map_escape"
  (Parse.Term `!P i s. P = IS_SOME o char_escape_seq ==>
  FLAT (MAP char_escaped (DROP i (explode s))) =
  case str_findi P i s of
    NONE => DROP i (explode s)
  | SOME j => TAKE (j - i) (DROP i (explode s))
    ++ (case char_escape_seq (strsub s j) of NONE => "" | SOME s => explode s)
    ++ FLAT (MAP char_escaped (DROP (j + 1) (explode s)))`);
