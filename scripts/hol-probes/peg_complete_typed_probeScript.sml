(* Typed captures for the pegComplete reviewed rows.

   `pegCompleteTheory` is not built in the probe build, so these statements are
   replayed with `Parse.Term` in the core preamble scope; none of them mentions a
   pegComplete constant (they are pair, list and proposition facts). *)
load "preamble";
open HolKernel Parse boolLib bossLib;
open preamble;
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
