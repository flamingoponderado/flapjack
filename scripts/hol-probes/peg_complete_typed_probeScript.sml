(* Typed captures for the pegComplete reviewed rows.

   `pegCompleteTheory` is not built in the probe build, so these statements are
   replayed with `Parse.Term` in the preamble/ast scope; none of them mentions a
   pegComplete constant (they are pair, list, proposition and location facts, and
   `astTheory` brings in `locationTheory`'s `locs`/`Locs`/`merge_locs`). *)
load "preamble";
load "astTheory";
open HolKernel Parse boolLib bossLib;
open preamble locationTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = show_term "ALL_FST_NEQ_typed"
  (Parse.Term `!(p :'a # 'b) (x :'a).
     (!(y :'b). p <> (x,y)) <=> (?x0 y. p = (x0,y) /\ x0 <> x)`);
val _ = show_term "FST_NEQ_typed"
  (Parse.Term `!(p :'a # 'b) (x :'a).
     FST p <> x <=> (?x0 y. p = (x0,y) /\ x0 <> x)`);
val _ = show_term "MAP_EQ_CONS_typed"
  (Parse.Term `!(f :'a -> 'b) (l :'a list) (h :'b) (t :'b list).
     MAP f l = h::t <=> (?h0 t0. l = h0::t0 /\ f h0 = h /\ MAP f t0 = t)`);
val _ = show_term "elim_disjineq_typed"
  (Parse.Term `!(p :bool) (x :'a) (y :'a). p \/ x <> y <=> (x = y ==> p)`);
val _ = show_term "FST_EQ_typed"
  (Parse.Term `!(p :'a # 'b) (x :'a). FST p = x <=> (?y :'b. p = (x,y))`);
val _ = show_term "FST_IN_typed"
  (Parse.Term `!(p :'a # 'b) (s :'a -> bool). FST p IN s <=>
     (?tk l. p = (tk,l) /\ tk IN s)`);
val _ = show_term "FST_NOTIN_typed"
  (Parse.Term `!(p :'a # 'b) (s :'a -> bool). FST p NOTIN s <=>
     (?tk l. p = (tk,l) /\ tk NOTIN s)`);
val _ = show_term "disjImpI_typed"
  (Parse.Term `!(p :bool) (q :bool). ~p \/ q <=> (p ==> q)`);
val _ = show_term "elim_det_typed"
  (Parse.Term `!(P :'a -> bool) (y :'a). (!x. P x <=> (x = y)) ==> P y`);
val _ = show_term "pmap_EQ_typed"
  (Parse.Term `!(x :'c) (y :'d) (f :'a -> 'c) (g :'b -> 'd) (p :'a # 'b).
     (x,y) = (f ## g) p <=> (?x0 y0. p = (x0,y0) /\ x = f x0 /\ y = g y0)`);
val _ = show_term "leftLoc_def_typed"
  (Parse.Term `!(l1 :locn) (l2 :locn). (leftLoc :locs -> locn) (Locs l1 l2) = l1`);
val _ = show_term "rightLoc_def_typed"
  (Parse.Term `!(l1 :locn) (l2 :locn). (rightLoc :locs -> locn) (Locs l1 l2) = l2`);
val _ = show_term "merge_locs_LR_typed"
  (Parse.Term `!(l1 :locs) (l2 :locs). merge_locs l1 l2 =
     Locs ((leftLoc :locs -> locn) l1) ((rightLoc :locs -> locn) l2)`);
val _ = show_term "leftLoc_merge_locs_typed"
  (Parse.Term `!(l1 :locs) (l2 :locs).
     (leftLoc :locs -> locn) (merge_locs l1 l2) = (leftLoc :locs -> locn) l1`);
val _ = show_term "rightLoc_merge_locs_typed"
  (Parse.Term `!(l1 :locs) (l2 :locs).
     (rightLoc :locs -> locn) (merge_locs l1 l2) = (rightLoc :locs -> locn) l2`);
val _ = show_term "list_case_lemma_typed"
  (Parse.Term `!(x :'a) (a :'a list) (f :'a -> 'a list -> 'a list).
     ([x] = (case a of [] => [] | h::t => f h t)) <=>
     (a <> [] /\ [x] = f (HD a) (TL a))`);
val _ = show_term "option_case_eq_typed"
  (Parse.Term `!(optv :'a option) (n :'b) (v :'b) (sf :'a -> 'b).
     (option_CASE optv n sf = v) <=>
     ((optv = NONE /\ n = v) \/ (?v0. optv = SOME v0 /\ sf v0 = v))`);
val _ = show_term "merge_list_locs_HDLAST_typed"
  (Parse.Term `!(t :locs list) (h :locs).
     merge_list_locs (h::t) = merge_locs h (LAST (h::t))`);
val _ = show_term "FLAT_EQ_CONS_typed"
  (Parse.Term `!(ll :'a list list) (h :'a) (t :'a list).
     FLAT ll = h::t <=>
     (?p t0 s. ll = p ++ [h::t0] ++ s /\ EVERY ((=) []) p /\ FLAT (t0::s) = t)`);
