(* Typed statements of the HOL `alignment` and `words` declarations ported in
   `Flapjack/Misc/Alignment.lean` and `Flapjack/Misc/Words/*.lean`, from the
   built HOL4 core theories (no rebuild). *)
load "alignmentTheory";
load "wordsTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
fun show_thm label th =
  if null (hyp th) then (print label; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show_thm "align_def_typed=" alignmentTheory.align_def;
val _ = show_thm "aligned_def_typed=" alignmentTheory.aligned_def;
val _ = show_thm "byte_align_def_typed=" alignmentTheory.byte_align_def;
val _ = show_thm "byte_aligned_def_typed=" alignmentTheory.byte_aligned_def;
val _ = show_thm "aligned_add_sub_typed=" alignmentTheory.aligned_add_sub;
val _ = show_thm "word_slice_def_typed=" wordsTheory.word_slice_def;
val _ = show_thm "w2s_def_typed=" wordsTheory.w2s_def;
val _ = show_thm "word_to_hex_string_def_typed=" wordsTheory.word_to_hex_string_def;
val _ = show_thm "word_replicate_def_typed=" wordsTheory.word_replicate_def;
val _ = show_thm "align_ls_typed=" alignmentTheory.align_ls;
val _ = show_thm "aligned_between_typed=" alignmentTheory.aligned_between;
val _ = show_thm "WORD_LOWER_EQ_TRANS_typed=" wordsTheory.WORD_LOWER_EQ_TRANS;
val _ = show_thm "align_shift_typed=" alignmentTheory.align_shift;
val _ = show_thm "align_w2n_typed=" alignmentTheory.align_w2n;
val _ = show_thm "aligned_w2n_typed=" alignmentTheory.aligned_w2n;
val _ = show_thm "aligned_align_typed=" alignmentTheory.aligned_align;
val _ = show_thm "align_0_typed=" alignmentTheory.align_0;
val _ = show_thm "align_align_typed=" alignmentTheory.align_align;
val _ = show_thm "align_aligned_typed=" alignmentTheory.align_aligned;
val _ = show_thm "byte_align_aligned_typed=" alignmentTheory.byte_align_aligned;
val _ = show_thm "byte_aligned_add_typed=" alignmentTheory.byte_aligned_add;
val _ = show_thm "align_bitwise_and_typed=" alignmentTheory.align_bitwise_and;
val _ = show_thm "aligned_bitwise_and_typed=" alignmentTheory.aligned_bitwise_and;
val _ = show_thm "aligned_0_typed=" alignmentTheory.aligned_0;
val _ = show_thm "aligned_add_sub_cor_typed=" alignmentTheory.aligned_add_sub_cor;
val _ = show_thm "aligned_imp_typed=" alignmentTheory.aligned_imp;
val _ = show_thm "MOD_0_aligned_typed=" alignmentTheory.MOD_0_aligned;
val _ = show_thm "aligned_ge_dim_typed=" alignmentTheory.aligned_ge_dim;
val _ = show_thm "lt_align_eq_0_typed=" alignmentTheory.lt_align_eq_0;
val _ = show_thm "pow2_eq_0_typed=" alignmentTheory.pow2_eq_0;
val _ = show_thm "aligned_pow2_typed=" alignmentTheory.aligned_pow2;
val _ = show_thm "aligned_or_typed=" alignmentTheory.aligned_or;
val _ = show_thm "aligned_lsl_leq_typed=" alignmentTheory.aligned_lsl_leq;
val _ = show_thm "aligned_lsl_typed=" alignmentTheory.aligned_lsl;
val _ = show_thm "aligned_mul_shift_1_typed=" alignmentTheory.aligned_mul_shift_1;
val _ = show_thm "aligned_add_sub_prod_typed=" alignmentTheory.aligned_add_sub_prod;
val _ = show_thm "align_lo_typed=" alignmentTheory.align_lo;
val _ = show_thm "align_align_MAX_typed=" alignmentTheory.align_align_MAX;
val _ = show_thm "aligned_add_pow_typed=" alignmentTheory.aligned_add_pow;
val _ = show_thm "aligned_1_lsb_typed=" alignmentTheory.aligned_1_lsb;
val _ = show_thm "align_add_aligned_typed=" alignmentTheory.align_add_aligned;
val _ = show_thm "word_msb_align_typed=" alignmentTheory.word_msb_align;
val _ = show_thm "align_add_aligned_gen_typed=" alignmentTheory.align_add_aligned_gen;
val _ = show_thm "aligned_add_sub_123_typed=" alignmentTheory.aligned_add_sub_123;
