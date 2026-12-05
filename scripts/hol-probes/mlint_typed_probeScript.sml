(* Typed captures for the mlint reviewed rows. *)
load "preamble";
load "mlintTheory";
open HolKernel Parse boolLib bossLib;
open preamble mlintTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy="mlint",Name=name} of
    NONE => print (label ^ "=<not found in mlint>\n")
  | SOME (th,_) => show label th;

val _ = emit "toChar_def_typed" "toChar_def";
val _ = emit "exp_for_dec_enc_def_typed" "exp_for_dec_enc_def";
val _ = emit "padLen_DEC_def_typed" "padLen_DEC_def";
val _ = emit "maxSmall_DEC_def1_typed" "maxSmall_DEC_def1";
val _ = emit "num_to_chars_def_typed" "num_to_chars_def";
val _ = emit "int_to_string_def_typed" "int_to_string_def";
val _ = emit "toString_def1_typed" "toString_def1";
val _ = emit "num_to_str_def_typed" "num_to_str_def";
val _ = emit "fromChar_unsafe_def_typed" "fromChar_unsafe_def";
val _ = emit "fromChar_def_typed" "fromChar_def";
val _ = emit "fromChars_range_unsafe_def_typed" "fromChars_range_unsafe_def";
val _ = emit "fromChars_range_def_typed" "fromChars_range_def";
val _ = emit "fromChars_unsafe_def_typed" "fromChars_unsafe_def";
val _ = emit "fromChars_def_typed" "fromChars_def";
val _ = emit "fromString_unsafe_def_typed" "fromString_unsafe_def";
val _ = emit "fromString_def_typed" "fromString_def";
val _ = emit "fromNatString_def_typed" "fromNatString_def";
val _ = emit "int_cmp_def_typed" "int_cmp_def";
val _ = emit "num_gcd_def_typed" "num_gcd_def";
val _ = emit "int_gcd_def_typed" "int_gcd_def";
val _ = emit "toChar_HEX_typed" "toChar_HEX";
