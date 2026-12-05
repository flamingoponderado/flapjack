(* Typed HOL numposrepTheory n2l_def at the pinned HOL revision. *)
load "bossLib";
load "numposrepTheory";
load "bitTheory";
open HolKernel Parse boolLib bossLib numposrepTheory;
val _ = Globals.linewidth := 1000;
fun show_thm label th =
  (print label; print "=";
   Lib.with_flag (Globals.show_types, true) print_term (concl th);
   print "\n");
fun show_term label tm =
  (print label; print "=";
   Lib.with_flag (Globals.show_types, true) print_term tm;
   print "\n");
val _ = show_thm "n2l_def_typed" numposrepTheory.n2l_def;
val _ = show_thm "num_from_oct_list_def_typed" numposrepTheory.num_from_oct_list_def;
val _ = show_thm "num_from_dec_list_def_typed" numposrepTheory.num_from_dec_list_def;
val _ = show_thm "num_from_hex_list_def_typed" numposrepTheory.num_from_hex_list_def;
val _ = show_thm "num_to_bin_list_def_typed" numposrepTheory.num_to_bin_list_def;
val _ = show_thm "num_to_oct_list_def_typed" numposrepTheory.num_to_oct_list_def;
val _ = show_thm "num_to_dec_list_def_typed" numposrepTheory.num_to_dec_list_def;
val _ = show_thm "num_to_hex_list_def_typed" numposrepTheory.num_to_hex_list_def;
val _ = show_thm "BOOLIFY_def_typed" numposrepTheory.BOOLIFY_def;
val _ = show_thm "n2lA_def_typed" numposrepTheory.n2lA_def;
val _ = show_thm "n2lA_n2l_typed" numposrepTheory.n2lA_n2l;
val _ = show_thm "n2l_n2lA_typed" numposrepTheory.n2l_n2lA;
val _ = show_thm "l2n_APPEND_typed" numposrepTheory.l2n_APPEND;
val _ = show_thm "l2n_SNOC_0_typed" numposrepTheory.l2n_SNOC_0;
val _ = show_thm "l2n_eq_0_typed" numposrepTheory.l2n_eq_0;
val _ = show_thm "l2n_n2l_typed" numposrepTheory.l2n_n2l;
val _ = show_thm "l2n2_typed" numposrepTheory.l2n2;
val _ = show_thm "l2n_PAD_RIGHT_0_typed" numposrepTheory.l2n_PAD_RIGHT_0;
val _ = show_thm "l2n_dropWhile_0_typed" numposrepTheory.l2n_dropWhile_0;
val _ = show_thm "n2l_BOUND_typed" numposrepTheory.n2l_BOUND;
val _ = show_thm "num_bin_list_typed" numposrepTheory.num_bin_list;
val _ = show_thm "num_dec_list_typed" numposrepTheory.num_dec_list;
val _ = show_thm "num_oct_list_typed" numposrepTheory.num_oct_list;
val _ = show_thm "num_hex_list_typed" numposrepTheory.num_hex_list;
val _ = show_thm "LENGTH_n2l_typed" numposrepTheory.LENGTH_n2l;
val _ = show_thm "LENGTH_l2n_typed" numposrepTheory.LENGTH_l2n;
val _ = show_thm "l2n_DIGIT_typed" numposrepTheory.l2n_DIGIT;
val _ = show_thm "EL_n2l_typed" numposrepTheory.EL_n2l;
val _ = show_thm "BIT_l2n_2_typed" numposrepTheory.BIT_l2n_2;
val _ = show_thm "l2n_2_neg_typed" numposrepTheory.l2n_2_neg;
val _ = show_thm "LOG_l2n_typed" numposrepTheory.LOG_l2n;
val _ = show_thm "n2lA_10_typed" numposrepTheory.n2lA_10;
val _ = show_term "MOD_EQ_0_0_typed"
  (Parse.Term `!n b. 0 < b ==> (n MOD b = 0) ==> n < b ==> (n = 0)`);
val _ = show_term "LOG_DIV_LESS_typed"
  (Parse.Term `!b n. b <= n /\ 1 < b ==> LOG b (n DIV b) < LOG b n`);
val _ = show_term "lem_typed"
  (Parse.Term `!b n. 1 < b ==> PRE (LENGTH (n2l b n)) <= LENGTH (n2l b (n DIV b))`);
val _ = show_term "EXP_MONO_typed"
  (Parse.Term `!b m n x. 1 < b /\ m < n /\ x < b ** m ==> (b ** m + x < b ** n)`);
val _ = show_term "l2n_b_1_typed"
  (Parse.Term `!b. 1 < b ==> (l2n b [1] = 1)`);
val _ = show_term "n2l_l2n_general_typed"
  (Parse.Term `!b n l. 1 < b /\ EVERY ($> b) l /\ (n = l2n b l) ==>
     (n2l b n = if n = 0 then [0] else TAKE (SUC (LOG b n)) l)`);
val _ = show_thm "n2l_l2n_typed" numposrepTheory.n2l_l2n;
val _ = show_thm "BIT_num_from_bin_list_typed" numposrepTheory.BIT_num_from_bin_list;
val _ = show_thm "EL_num_to_bin_list_typed" numposrepTheory.EL_num_to_bin_list;
val _ = show_thm "l2n_max_typed" numposrepTheory.l2n_max;
val _ = show_thm "l2n_11_typed" numposrepTheory.l2n_11;
val _ = show_thm "LOG_l2n_dropWhile_typed" numposrepTheory.LOG_l2n_dropWhile;
val _ = show_thm "BITV_def_typed" bitTheory.BITV_def;
val _ = show_thm "MOD_2EXP_def_typed" bitTheory.MOD_2EXP_def;
val _ = show_thm "DIV_2EXP_def_typed" bitTheory.DIV_2EXP_def;
val _ = show_thm "TIMES_2EXP_def_typed" bitTheory.TIMES_2EXP_def;
val _ = show_thm "DIVMOD_2EXP_def_typed" bitTheory.DIVMOD_2EXP_def;
val _ = show_thm "SBIT_def_typed" bitTheory.SBIT_def;
val _ = show_thm "BITS_def_typed" bitTheory.BITS_def;
val _ = show_thm "l2n_pow2_compute_typed" numposrepTheory.l2n_pow2_compute;
val _ = show_thm "n2l_pow2_compute_typed" numposrepTheory.n2l_pow2_compute;
val _ = show_thm "BITWISE_def_typed" bitTheory.BITWISE_def;
val _ = show_thm "BITWISE_EVAL_typed" bitTheory.BITWISE_EVAL;
val _ = show_thm "BITWISE_l2n_2_typed" numposrepTheory.BITWISE_l2n_2;
val _ = show_term "l2n2_empty_typed" (Parse.Term `l2n2 [] = ZERO`);
val _ = show_term "l2n2_cons0_typed" (Parse.Term `!t. l2n2 (0::t) = numeral$iDUB (l2n2 t)`);
val _ = show_term "l2n2_cons1_typed" (Parse.Term `!t. l2n2 (1::t) = arithmetic$BIT1 (l2n2 t)`);
