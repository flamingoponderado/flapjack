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

val _ = emit_term "compare_lem2_typed" ``!cmp1 cmp2 n l1 l2.
  good_cmp cmp1 /\
  good_cmp cmp2 /\
  (!k.
    (!y p_1' y' p_1''.
       (k <> key_set cmp1 p_1' \/ ~MEM (p_1',y) l1) /\
       (k <> key_set cmp1 p_1'' \/ ~MEM (p_1'',y') l2)) \/
    (?x y p_1' p_1''.
      (k = key_set cmp1 p_1' /\ MEM (p_1',x) l1) /\
      (k = key_set cmp1 p_1'' /\ MEM (p_1'',y) l2) /\ cmp2 x y = Equal)) /\
  SORTED (\(x,y) (x',y'). cmp1 x x' = Less) l2 /\
  SORTED (\(x,y) (x',y'). cmp1 x x' = Less) l1 /\
  n <= LENGTH l1 /\
  n <= LENGTH l2 /\
  LIST_REL (\(p1,p2) (p1',p2'). pair_cmp cmp1 cmp2 (p1,p2) (p1',p2') = Equal)
    (TAKE n l1) (TAKE n l2) /\
  n <> LENGTH l1
  ==>
  n <> LENGTH l2 /\
  (\(p1,p2) (p1',p2'). pair_cmp cmp1 cmp2 (p1,p2) (p1',p2') = Equal)
    (EL n l1) (EL n l2)``;

val _ = emit_term "compare_thm1_typed" ``!cmp1 cmp2 t1 t2.
  good_cmp cmp1 /\
  good_cmp cmp2 /\
  invariant cmp1 t1 /\
  invariant cmp1 t2 /\
  compare cmp1 cmp2 t1 t2 = Equal
  ==>
  fmap_rel (\x y. cmp2 x y = Equal) (to_fmap cmp1 t1) (to_fmap cmp1 t2)``;

val _ = emit_term "compare_thm2_typed" ``!cmp1 cmp2 t1 t2.
  good_cmp cmp1 /\
  good_cmp cmp2 /\
  invariant cmp1 t1 /\
  invariant cmp1 t2 /\
  fmap_rel (\x y. cmp2 x y = Equal) (to_fmap cmp1 t1) (to_fmap cmp1 t2)
  ==>
  compare cmp1 cmp2 t1 t2 = Equal``;

val _ = emit_term "compare_thm_typed" ``!cmp1 cmp2 t1 t2.
  good_cmp cmp1 /\
  good_cmp cmp2 /\
  invariant cmp1 t1 /\
  invariant cmp1 t2
  ==>
  (compare cmp1 cmp2 t1 t2 = Equal
   <=>
   fmap_rel (\x y. cmp2 x y = Equal) (to_fmap cmp1 t1) (to_fmap cmp1 t2))``;

val _ = emit_term "map_thm_typed" ``!t.
  good_cmp cmp /\ invariant cmp t
  ==>
  invariant cmp (map f t) /\ to_fmap cmp (map f t) = f o_f to_fmap cmp t``;

val _ = emit_term "bigunion_key_sets_typed" ``!cmp1.
  good_cmp cmp1 /\
  good_cmp cmp2 /\
  resp_equiv2 cmp1 cmp2 f
  ==>
  BIGUNION (IMAGE (\x. key_set cmp2 (f x)) (key_set cmp1 x)) =
  key_set cmp2 (CHOICE (IMAGE f (key_set cmp1 x)))``;

val _ = OS.Process.exit OS.Process.success;
