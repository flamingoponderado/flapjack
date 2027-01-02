load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="balanced_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => (print (label ^ "=");
      app (fn h => (print_term h; print " ==> ")) (hyp th);
      print_term (concl th); print "\n");

val _ = emit_exported "bounded_all_def_typed" "bounded_all_def";

val _ = emit_term "hedgeUnion_thm_typed" ``!cmp blo bhi t1 t2.
  good_cmp cmp /\
  invariant cmp t1 /\
  invariant cmp t2 /\
  bounded_all cmp blo bhi t1 /\
  bounded_root cmp blo bhi t2
  ==>
  invariant cmp (hedgeUnion cmp blo bhi t1 t2) /\
  to_fmap cmp (hedgeUnion cmp blo bhi t1 t2) =
    restrict_domain cmp blo bhi (to_fmap cmp t1 ⊌ to_fmap cmp t2)``;

val _ = emit_term "union_thm_typed" ``!cmp blo bhi t1 t2.
  good_cmp cmp /\ invariant cmp t1 /\ invariant cmp t2
  ==>
  invariant cmp (union cmp t1 t2) /\
  to_fmap cmp (union cmp t1 t2) = (to_fmap cmp t1 ⊌ to_fmap cmp t2)``;

val _ = emit_term "lookup_union_typed" ``!cmp t1 t2 k.
  good_cmp cmp /\ invariant cmp t1 /\ invariant cmp t2
  ==>
  lookup cmp k (union cmp t1 t2) =
    case lookup cmp k t1 of
      NONE => lookup cmp k t2
    | SOME v => SOME v``;

val _ = emit_term "restrict_domain_partition_typed" ``!cmp x l h t1 t2.
  good_cmp cmp /\
  x IN restrict_set cmp l h /\
  restrict_domain cmp l (SOME x) t2 SUBMAP t1 /\
  restrict_domain cmp (SOME x) h t1 SUBMAP t2 /\
  key_set cmp x NOTIN FDOM t1 /\
  key_set cmp x NOTIN FDOM t2
  ==>
  (restrict_domain cmp l h t1) ⊌ (restrict_domain cmp l h t2) =
    (restrict_domain cmp l (SOME x) t1) ⊌
      (restrict_domain cmp (SOME x) h t2)``;

val _ = emit_term "restrict_domain_union_swap_typed" ``!cmp a blo kx r2 bhi t1'.
  good_cmp cmp ==>
    (a ⊌ restrict_domain cmp blo (SOME kx) (to_fmap cmp r2)) ⊌
      restrict_domain cmp (SOME kx) bhi (to_fmap cmp t1') =
    (a ⊌ restrict_domain cmp (SOME kx) bhi (to_fmap cmp t1')) ⊌
      restrict_domain cmp blo (SOME kx) (to_fmap cmp r2)``;

val _ = emit_term "restrict_domain_extend_typed" ``!cmp s kx x t1 t1' blo bhi.
  good_cmp cmp /\
  invariant cmp (Bin s kx x t1 t1') /\
  kx IN restrict_set cmp blo bhi
  ==>
  restrict_domain cmp blo (SOME kx) (to_fmap cmp t1) =
    restrict_domain cmp blo bhi (to_fmap cmp t1) /\
  restrict_domain cmp (SOME kx) bhi (to_fmap cmp t1') =
    restrict_domain cmp blo bhi (to_fmap cmp t1')``;

val _ = emit_term "restrict_domain_combine_typed" ``!cmp kx k blo bhi r2.
  good_cmp cmp /\
  key_set cmp kx <> k /\
  kx IN restrict_set cmp blo bhi
  ==>
  FLOOKUP (restrict_domain cmp (SOME kx) bhi (to_fmap cmp r2) ⊌
           restrict_domain cmp blo (SOME kx) (to_fmap cmp r2)) k =
  FLOOKUP (restrict_domain cmp blo bhi (to_fmap cmp r2)) k``;

val _ = emit_term "bounded_all_shrink1_typed" ``!t blo bhi.
  good_cmp cmp /\
  bounded_all cmp blo bhi t /\
  key_ordered cmp kx t Greater
  ==>
  bounded_all cmp blo (SOME kx) t``;

val _ = emit_term "bounded_all_shrink2_typed" ``!t blo bhi.
  good_cmp cmp /\
  bounded_all cmp blo bhi t /\
  key_ordered cmp kx t Less
  ==>
  bounded_all cmp (SOME kx) bhi t``;

val _ = emit_term "bounded_restrict_id_typed" ``!t.
  good_cmp cmp /\ bounded_all cmp blo bhi t
  ==>
  restrict_domain cmp blo bhi (to_fmap cmp t) = to_fmap cmp t``;

val _ = emit_term "restrict_domain_empty_typed" ``good_cmp cmp ==>
  restrict_domain cmp blo (SOME kx)
    (restrict_domain cmp (SOME kx) bhi t) = FEMPTY /\
  restrict_domain cmp (SOME kx) bhi
    (restrict_domain cmp blo (SOME kx) t) = FEMPTY``;

val _ = emit_term "bounded_all_NONE_typed" ``!cmp t.
  bounded_all cmp NONE NONE t``;

val _ = emit_term "restrict_domain_FMERGE_WITH_KEY_typed"
  ``!cmp lo hi f m1 m2.
  restrict_domain cmp lo hi (FMERGE_WITH_KEY f m1 m2) =
    FMERGE_WITH_KEY f (restrict_domain cmp lo hi m1)
      (restrict_domain cmp lo hi m2)``;
