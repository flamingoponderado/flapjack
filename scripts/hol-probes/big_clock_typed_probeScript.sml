(* Typed captures for bigClockScript.sml. *)
load "preamble";
load "bigClockTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "bigClock", Name = name} of
    NONE => raise Fail (label ^ " is not exported by bigClock")
  | SOME (th, _) => show label th;

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]);
   print "\n");

val _ = replay "big_unclocked_unchanged_typed"
  "!(ck :bool) (env :v sem_env) (s :'ffi state) (e :exp) (r1 :'ffi state # (v, v) result). \
   \ evaluate ck env s e r1 ==> (ck = F) ==> \
   \ (~((SND r1) = Rerr (Rabort Rtimeout_error :v error_result)) /\\ \
   \  s.clock = (FST r1).clock) /\\ \
   \ (!(ck :bool) (env :v sem_env) (s :'ffi state) (es :exp list) \
   \    (r1 :'ffi state # (v list, v) result). \
   \  evaluate_list ck env s es r1 ==> (ck = F) ==> \
   \  (~((SND r1) = Rerr (Rabort Rtimeout_error :v error_result)) /\\ \
   \   s.clock = (FST r1).clock)) /\\ \
   \ !(ck :bool) (env :v sem_env) (s :'ffi state) (v :v) (pes :(pat # exp) list) \
   \  (err_v :v) (r1 :'ffi state # (v, v) result). \
   \ evaluate_match ck env s v pes err_v r1 ==> (ck = F) ==> \
   \ (~((SND r1) = Rerr (Rabort Rtimeout_error :v error_result)) /\\ \
   \  s.clock = (FST r1).clock)";
val _ = replay "lemma_typed"
  "!(s :'ffi state) (c :num) (r :v store_v list) (io :'ffi ffi_state). \
   \ ((s with clock := c) with <| refs := r; ffi := io |>) = \
   \ (s with <| clock := c; refs := r; ffi := io |>)";
val _ = emit "with_clock_refs_typed" "with_clock_refs";
val _ = emit "big_unclocked_ignore_typed" "big_unclocked_ignore";
val _ = replay "with_clock_with_clock_typed"
  "!(s :'ffi state) (a :num) (b :num). \
   \ (s with clock := a) with clock := b = (s with clock := b)";
val _ = emit "big_unclocked_typed" "big_unclocked";
val _ = emit "add_to_counter_typed" "add_to_counter";
