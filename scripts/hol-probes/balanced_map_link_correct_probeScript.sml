load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib BasicProvers comparisonTheory pred_setTheory finite_mapTheory arithmeticTheory balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = emit_term "link_balanced_lem1_typed" ``!r rz l.
  balanced r rz /\
  delta * (l + 1) < r + (rz + 1)
  ==> almost_balancedL (l + (r + 2)) rz``;

val _ = emit_term "link_balanced_lem2_typed" ``!r l ly.
  balanced ly l /\
  ~(delta * (l + (ly + 1)) < r + 1) /\
  delta * (r + 1) < l + (ly + 1)
  ==> almost_balancedR ly (SUC (l + r) + 1)``;

val _ = emit_term "link_balanced_lem3_typed" ``!r l.
  ~(delta * (l + 1) < r + 1) /\
  ~(delta * (r + 1) < l + 1)
  ==> balanced (l + 1) (r + 1)``;

val _ = emit_term "link2_balanced_lem_typed" ``balanced lx l /\
  balanced r ry /\
  delta * (l + lx + 1) < r + ry + 1 ==>
    almost_balancedL (l + lx + r + 1) ry``;

val _ = emit_term "link2_balanced_lem2_typed" ``balanced lx l /\
  balanced r ry /\
  ~(delta * (l + lx + 1) < r + ry + 1) /\
  delta * (r + ry + 1) < l + lx + 1 ==>
    almost_balancedR lx (l + r + ry + 1)``;

val _ = emit_term "link_thm_typed" ``!k v l r.
  good_cmp cmp /\
  invariant cmp l /\
  invariant cmp r /\
  key_ordered cmp k l Greater /\
  key_ordered cmp k r Less
  ==>
  invariant cmp (link k v l r) /\
  to_fmap cmp (link k v l r) =
    (FUNION (to_fmap cmp l) (to_fmap cmp r)) |+ (key_set cmp k,v)``;

val _ = emit_term "link2_thm_typed" ``!l r.
  good_cmp cmp /\
  invariant cmp l /\
  invariant cmp r /\
  key_ordered cmp k l Greater /\
  key_ordered cmp k r Less ==>
  invariant cmp (link2 l r) /\
  to_fmap cmp (link2 l r) = FUNION (to_fmap cmp l) (to_fmap cmp r)``;
