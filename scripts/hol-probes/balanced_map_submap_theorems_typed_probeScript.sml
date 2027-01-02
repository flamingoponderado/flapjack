(* Typed captures for balanced_map splitLookup, submap and map_keys lemmas. *)
load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib;
open balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

fun capture label _ tm = (emit_term label tm);

val _ = emit_term "splitLookup_thm_typed" ``!t lt v gt.
  good_cmp cmp /\ invariant cmp t /\ (lt,v,gt) = splitLookup cmp k t
  ==>
  invariant cmp lt /\ invariant cmp gt /\
  FLOOKUP (to_fmap cmp t) (key_set cmp k) = v /\
  key_ordered cmp k lt Greater /\
  key_ordered cmp k gt Less /\
  to_fmap cmp t =
    case v of
      NONE => FUNION (to_fmap cmp lt) (to_fmap cmp gt)
    | SOME v => (FUNION (to_fmap cmp lt) (to_fmap cmp gt)) |+ (key_set cmp k, v)``;

val _ = capture "submap_prime_thm_typed" "submap'_thm" ``!cmp f t1 t2.
  good_cmp cmp /\ invariant cmp t1 /\ invariant cmp t2
  ==>
  (submap' cmp f t1 t2 <=>
   !k v. lookup cmp k t1 = SOME v ==> ?v'. lookup cmp k t2 = SOME v' /\ f v v')``;

val _ = emit_term "isSubmapOfBy_thm_typed" ``!cmp f t1 t2.
  good_cmp cmp /\ invariant cmp t1 /\ invariant cmp t2
  ==>
  (isSubmapOfBy cmp f t1 t2 <=>
   !k v. lookup cmp k t1 = SOME v ==> ?v'. lookup cmp k t2 = SOME v' /\ f v v')``;

val _ = emit_term "isSubmapOf_thm_typed" ``!cmp t1 t2.
  good_cmp cmp /\ invariant cmp t1 /\ invariant cmp t2
  ==>
  (isSubmapOf cmp t1 t2 <=>
   !k v. lookup cmp k t1 = SOME v ==> lookup cmp k t2 = SOME v)``;

val _ = emit_term "map_keys_def_typed" ``!cmp f t.
  map_keys cmp f t =
    fromList cmp (MAP (\(k,v). (f k, v)) (toAscList t))``;

val _ = emit_term "in_lift_key_typed" ``!cmp k v l.
  good_cmp cmp /\
  SORTED (λ(x,y:'a) (x',y':'a). cmp x x' = Less) l /\
  transitive (λ(x,y:'a) (x',y':'a). cmp x x' = Less)
  ==>
  ((k,v) ∈ lift_key cmp (set l) <=>
    ALOOKUP (MAP (λ(x,y). (key_set cmp x, y)) l) k = SOME v)``;

val _ = emit_term "image_lem_typed" ``good_cmp cmp1
  ==> IMAGE (λx. key_set cmp2 (f x)) (key_set cmp1 k'') =
      { key_set cmp2 (f x) | x | cmp1 x k'' = Equal }``;

val _ = OS.Process.exit OS.Process.success;
