(* Typed captures for the balanced_map restriction-domain helper theorems. *)
load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib;
open balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = emit_term "restrict_domain_union_typed" ``!cmp lo hi m1 m2.
  restrict_domain cmp lo hi (FUNION m1 m2) =
    FUNION (restrict_domain cmp lo hi m1) (restrict_domain cmp lo hi m2)``;

val _ = emit_term "restrict_domain_update_typed" ``!cmp lo hi m1 k v.
  good_cmp cmp
  ⇒
  restrict_domain cmp lo hi (m1 |+ (key_set cmp k,v)) =
   if k ∈ restrict_set cmp lo hi then
     restrict_domain cmp lo hi m1 |+ (key_set cmp k,v)
   else
     restrict_domain cmp lo hi m1``;

val _ = OS.Process.exit OS.Process.success;
