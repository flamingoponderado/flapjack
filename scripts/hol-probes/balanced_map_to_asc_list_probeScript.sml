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

val _ = emit_exported "lift_key_def_typed" "lift_key_def";

val _ = emit_term "toAscList_helper_typed" ``!cmp l t.
  good_cmp cmp /\
  invariant cmp t /\
  SORTED (λ(x,y) (x',y'). cmp x x' = Less) l /\
  (∀k1 v1 k2 v2.
     MEM (k1,v1) l /\ FLOOKUP (to_fmap cmp t) (key_set cmp k2) = SOME v2 ⇒
     cmp k2 k1 = Less)
  ⇒
  SORTED (λ(x,y) (x',y'). cmp x x' = Less)
         (foldrWithKey (λk x xs. (k,x)::xs) l t) /\
  lift_key cmp (set (foldrWithKey (λk x xs. (k,x)::xs) l t)) =
    set (fmap_to_alist (to_fmap cmp t)) ∪ lift_key cmp (set l)``;
val _ = emit_exported "toAscList_thm_typed" "toAscList_thm";
val _ = emit_exported "MAP_FST_toAscList_typed" "MAP_FST_toAscList";
val _ = emit_exported "MEM_toAscList_typed" "MEM_toAscList";
val _ = emit_exported "ALOOKUP_toAscList_typed" "ALOOKUP_toAscList";
