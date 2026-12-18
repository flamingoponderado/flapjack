(* Typed source declarations for num_tree_enc_dec. Labels avoid apostrophes so
   the row printer can parse them. *)
load "preamble";
load "num_tree_enc_decTheory";
open HolKernel Parse boolLib bossLib;
open preamble num_tree_enc_decTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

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

val _ = dt_label "num_tree_typed" "num_tree";
val _ = show "num_tree_enc_prime_def_typed" num_tree_enc_decTheory.num_tree_enc'_def;
val _ = show "dec_ok_fix_res_typed" num_tree_enc_decTheory.dec_ok_fix_res;
val _ = show "num_tree_dec_prime_def_typed" num_tree_enc_decTheory.num_tree_dec'_def;
val _ = show "dec_ok_num_tree_dec_prime_typed" num_tree_enc_decTheory.dec_ok_num_tree_dec';
val _ = show "num_tree_enc_def_typed" num_tree_enc_decTheory.num_tree_enc_def;
val _ = show "num_tree_dec_def_typed" num_tree_enc_decTheory.num_tree_dec_def;
val _ = show "dec_ok_num_tree_dec_typed" num_tree_enc_decTheory.dec_ok_num_tree_dec;
val _ = show "num_tree_enc_dec_ok_typed" num_tree_enc_decTheory.num_tree_enc_dec_ok;
val _ = show "imp_enc_dec_ok_typed" num_tree_enc_decTheory.imp_enc_dec_ok;
val _ = show "nth_def_typed" num_tree_enc_decTheory.nth_def;
val _ = show "num_enc_prime_def_typed" num_tree_enc_decTheory.num_enc'_def;
val _ = show "num_dec_prime_def_typed" num_tree_enc_decTheory.num_dec'_def;
val _ = show "num_dec_enc_typed" num_tree_enc_decTheory.num_dec_enc';
val _ = show "int_enc_prime_def_typed" num_tree_enc_decTheory.int_enc'_def;
val _ = show "int_dec_prime_def_typed" num_tree_enc_decTheory.int_dec'_def;
val _ = show "int_dec_enc_typed" num_tree_enc_decTheory.int_dec_enc';
val _ = show "bool_enc_prime_def_typed" num_tree_enc_decTheory.bool_enc'_def;
val _ = show "bool_dec_prime_def_typed" num_tree_enc_decTheory.bool_dec'_def;
val _ = show "bool_dec_enc_typed" num_tree_enc_decTheory.bool_dec_enc';
val _ = show "chr_enc_prime_def_typed" num_tree_enc_decTheory.chr_enc'_def;
val _ = show "chr_dec_prime_def_typed" num_tree_enc_decTheory.chr_dec'_def;
val _ = show "chr_enc_prime_thm_typed" num_tree_enc_decTheory.chr_enc'_thm;
val _ = show "list_enc_prime_def_typed" num_tree_enc_decTheory.list_enc'_def;
val _ = show "list_dec_prime_def_typed" num_tree_enc_decTheory.list_dec'_def;
val _ = show "list_enc_prime_mem_typed" num_tree_enc_decTheory.list_enc'_mem;
val _ = show "list_enc_prime_thm_typed" num_tree_enc_decTheory.list_enc'_thm;
val _ = show "list_enc_prime_cong_typed" num_tree_enc_decTheory.list_enc'_cong;
val _ = show "list_dec_prime_cong_typed" num_tree_enc_decTheory.list_dec'_cong;
val _ = show "list_chr_dec_prime_def_typed" num_tree_enc_decTheory.list_chr_dec'_def;
val _ = show "string_dec_prime_def_typed" num_tree_enc_decTheory.string_dec'_def;
val _ = show "string_dec_prime_intro_typed" num_tree_enc_decTheory.string_dec'_intro;
val _ = show "pair_enc_prime_def_typed" num_tree_enc_decTheory.pair_enc'_def;
val _ = show "pair_dec_prime_def_typed" num_tree_enc_decTheory.pair_dec'_def;
val _ = show "pair_enc_prime_fst_snd_typed" num_tree_enc_decTheory.pair_enc'_fst_snd;
val _ = show "pair_enc_prime_thm_typed" num_tree_enc_decTheory.pair_enc'_thm;
val _ = show "pair_enc_prime_cong_typed" num_tree_enc_decTheory.pair_enc'_cong;
val _ = show "pair_dec_prime_cong_typed" num_tree_enc_decTheory.pair_dec'_cong;
val _ = show "option_enc_prime_def_typed" num_tree_enc_decTheory.option_enc'_def;
val _ = show "option_dec_prime_def_typed" num_tree_enc_decTheory.option_dec'_def;
val _ = show "option_enc_prime_thm_typed" num_tree_enc_decTheory.option_enc'_thm;
val _ = show "option_enc_prime_some_typed" num_tree_enc_decTheory.option_enc'_some;
val _ = show "option_enc_prime_cong_typed" num_tree_enc_decTheory.option_enc'_cong;
val _ = show "option_dec_prime_cong_typed" num_tree_enc_decTheory.option_dec'_cong;
val _ = show "num_tree1_size_eq_typed" num_tree_enc_decTheory.num_tree1_size_eq;
val _ = show "num_tree_size_nth_typed" num_tree_enc_decTheory.num_tree_size_nth;
val _ = show "num_tree_size_nth_nth_typed" num_tree_enc_decTheory.num_tree_size_nth_nth;
val _ = show "word64_enc_prime_def_typed" num_tree_enc_decTheory.word64_enc'_def;
val _ = show "word64_dec_prime_def_typed" num_tree_enc_decTheory.word64_dec'_def;
val _ = show "word64_dec_enc_typed" num_tree_enc_decTheory.word64_dec_enc';
val _ = show "mlstring_enc_prime_def_typed" num_tree_enc_decTheory.mlstring_enc'_def;
val _ = show "mlstring_dec_prime_def_typed" num_tree_enc_decTheory.mlstring_dec'_def;
val _ = show "mlstring_dec_enc_typed" num_tree_enc_decTheory.mlstring_dec_enc';
val _ = show "MEM_num_tree_size_typed" num_tree_enc_decTheory.MEM_num_tree_size;
val _ = show "num_tree_size_def_typed" num_tree_enc_decTheory.num_tree_size_def;
