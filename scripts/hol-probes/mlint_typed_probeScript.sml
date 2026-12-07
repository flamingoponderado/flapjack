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

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

fun emit label name =
  case DB.lookup {Thy="mlint",Name=name} of
    NONE => print (label ^ "=<not found in mlint>\n")
  | SOME (th,_) => show label th;

val _ = show_term "add_lt_divisible_iff_typed"
  (Parse.Term `!(y :num) (n :num) (x :num). y MOD n = (0 :num) ==>
     (x + y < n <=> x < n /\ y = (0 :num))`);
val _ = show_term "ORD_HEX_BOUND1_typed"
  (Parse.Term `!(i :num). i < (10 :num) ==> (48 :num) <= ORD (HEX i)`);
val _ = show_term "ORD_HEX_BOUND2_typed"
  (Parse.Term `!(i :num). i < (10 :num) ==> ORD (HEX i) <= (57 :num)`);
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
val _ = emit "num_gcd_eq_gcd_typed" "num_gcd_eq_gcd";
val _ = emit "fromChar_eq_unsafe_typed" "fromChar_eq_unsafe";
val _ = emit "fromChars_range_unsafe_0_substring_thm_typed" "fromChars_range_unsafe_0_substring_thm";
val _ = emit "num_to_chars_thm_typed" "num_to_chars_thm";
val _ = emit "int_to_string_thm_typed" "int_to_string_thm";
val _ = emit "toString_thm_typed" "toString_thm";
val _ = emit "num_to_str_thm_typed" "num_to_str_thm";
val _ = emit "fromChars_eq_unsafe_typed" "fromChars_eq_unsafe";
val _ = emit "fromChar_unsafe_thm_typed" "fromChar_unsafe_thm";
val _ = emit "num_to_str_not_nil_typed" "num_to_str_not_nil";
val _ = emit "num_to_str_every_typed" "num_to_str_every";
val _ = emit "num_to_str_imp_cons_typed" "num_to_str_imp_cons";
val _ = emit "num_to_str_11_typed" "num_to_str_11";
val _ = emit "num_to_str_APPEND_11_typed" "num_to_str_APPEND_11";
val _ = emit "fromChars_range_unsafe_thm_typed" "fromChars_range_unsafe_thm";
val _ = emit "fromChars_range_unsafe_split_typed" "fromChars_range_unsafe_split";
val _ = emit "fromChars_range_unsafe_eq_typed" "fromChars_range_unsafe_eq";
val _ = emit "fromString_unsafe_thm_typed" "fromString_unsafe_thm";
val _ = emit "fromChar_IS_SOME_IFF_typed" "fromChar_IS_SOME_IFF";
val _ = emit "fromChars_range_IS_SOME_IFF_typed" "fromChars_range_IS_SOME_IFF";
val _ = emit "fromChars_IS_SOME_IFF_typed" "fromChars_IS_SOME_IFF";
val _ = emit "fromString_EQ_NONE_typed" "fromString_EQ_NONE";
val _ = show_term "toString_len_typed"
  (Parse.Term `!(i :num). STRLEN (toString i) + (1 :num) >= (2 :num)`);
val _ = show_term "fromString_hd_typed"
  (Parse.Term `!(i :num) (c :char). (HD (toString i) = c) ==> isDigit c`);
val _ = show_term "toString_len_1_typed"
  (Parse.Term `!(i :num). ~(HD (toString i) = #"~") /\ ~(HD (toString i) = #"-") /\ ~(HD (toString i) = #"+")`);
val _ = emit "fromChars_range_eq_unsafe_typed" "fromChars_range_eq_unsafe";
val _ = emit "padLen_DEC_eq_typed" "padLen_DEC_eq";
val _ = emit "maxSmall_DEC_def_typed" "maxSmall_DEC_def";
val _ = emit "toString_def_typed" "toString_def";
val _ = emit "fromString_toString_Num_typed" "fromString_toString_Num";
val _ = emit "fromString_toString_typed" "fromString_toString";
val _ = emit "fromNatString_toString_typed" "fromNatString_toString";
val _ = emit "fromString_thm_typed" "fromString_thm";
val _ = emit "fromString_eq_unsafe_typed" "fromString_eq_unsafe";
val _ = emit "fromString_int_to_string_typed" "fromString_int_to_string";
