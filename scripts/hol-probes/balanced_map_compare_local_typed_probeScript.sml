(* Typed captures for balanced_map comparison local lemmas and compare_good_cmp. *)
load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib;
open balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

fun capture label _ tm = emit_term label tm;

fun emit_exported label name =
  case DB.lookup {Thy="balanced_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => (print (label ^ "=");
      app (fn h => (print_term h; print " ==> ")) (hyp th);
      print_term (concl th); print "\n");

val _ = emit_term "compare_good_cmp_typed" ``!cmp1 cmp2.
  good_cmp cmp1 /\ good_cmp cmp2 ==> good_cmp (compare cmp1 cmp2)``;

val _ = emit_term "NONE_lem_typed" ``x = NONE <=> ~(?y. x = SOME y)``;

val _ = emit_term "pair_cmp_lem_typed" ``!cmp1 cmp2.
  pair_cmp cmp1 cmp2 (x1,x2) (y1,y2) = Equal <=>
    cmp1 x1 y1 = Equal /\ cmp2 x2 y2 = Equal``;

val _ = emit_term "strict_sorted_unique_typed" ``!cmp l x1 y1 x2 y2.
  good_cmp cmp /\
  SORTED (\(x,y) (x',y'). cmp x x' = Less) l /\
  MEM (x1,y1) l /\
  MEM (x2,y2) l /\
  cmp x1 x2 = Equal
  ==>
  x1 = x2 /\ y1 = y2``;

val _ = emit_term "strict_sorted_eq_el_typed" ``!cmp l m n.
  good_cmp cmp /\
  SORTED (\(x,y) (x',y'). cmp x x' = Less) l /\
  cmp (FST (EL m l)) (FST (EL n l)) = Equal /\
  m < LENGTH l /\
  n < LENGTH l
  ==>
  m = n``;

val _ = emit_term "EXT2_typed" ``!s1 s2.
  s1 = s2 <=> (!k v. (k,v) IN s1 <=> (k,v) IN s2)``;

val _ = emit_exported "all_distinct_up_to_def_typed" "all_distinct_up_to_def";

val _ = capture "FLOOKUP_EXT_prime_typed" "FLOOKUP_EXT'" ``!f1 f2.
  f1 = f2 <=> (!x. FLOOKUP f1 x = FLOOKUP f2 x)``;

val _ = emit_term "every_filter_typed"
  ``good_cmp cmp /\
    invariant cmp t /\
    (!k1 k2 x. cmp k1 k2 = Equal ==> f k1 x = f k2 x)
    ==>
    every f (filterWithKey f t)``;

val _ = OS.Process.exit OS.Process.success;
