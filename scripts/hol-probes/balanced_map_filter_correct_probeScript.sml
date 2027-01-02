load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib BasicProvers balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = emit_term "filter_lt_help_thm_typed" ``!cmp bound t.
  good_cmp cmp /\ invariant cmp t
  ==> invariant cmp (filterLt_help cmp bound t) /\
      to_fmap cmp (filterLt_help cmp bound t) =
        restrict_domain cmp NONE (SOME bound) (to_fmap cmp t)``;

val _ = emit_term "filterLt_thm_typed" ``!cmp bound t.
  good_cmp cmp /\ invariant cmp t
  ==> invariant cmp (filterLt cmp bound t) /\
      to_fmap cmp (filterLt cmp bound t) =
        restrict_domain cmp NONE bound (to_fmap cmp t)``;

val _ = emit_term "filter_gt_help_thm_typed" ``!cmp bound t.
  good_cmp cmp /\ invariant cmp t
  ==> invariant cmp (filterGt_help cmp bound t) /\
      to_fmap cmp (filterGt_help cmp bound t) =
        restrict_domain cmp (SOME bound) NONE (to_fmap cmp t)``;

val _ = emit_term "filterGt_thm_typed" ``!cmp bound t.
  good_cmp cmp /\ invariant cmp t
  ==> invariant cmp (filterGt cmp bound t) /\
      to_fmap cmp (filterGt cmp bound t) =
        restrict_domain cmp bound NONE (to_fmap cmp t)``;
