(* Typed statement captures for the first pure-constraint lemmas of
   infer_eCompleteScript.sml.  The theories defining the statement are loaded;
   the script statements are parsed with source types. *)
load "preamble";
load "infer_eSoundTheory";
load "envRelTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferTheory inferPropsTheory unifyTheory envRelTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

val _ = print "pure_add_constraints_success_typed=";
val _ = print_term (Parse.Term `
  !s constraints s'.
  t_wfs s ∧
  pure_add_constraints s constraints s'
  ⇒
  s SUBMAP s' ∧
  FDOM s ⊆ FDOM s' ∧
  t_compat s s' ∧
  t_wfs s'`);
val _ = print "\n";

val _ = print "t_compat_pure_add_constraints_1_typed=";
val _ = print_term (Parse.Term `
  !ls s sx.
  t_compat s sx ∧ EVERY (\x,y. t_walkstar sx x = t_walkstar sx y) ls
  ⇒
  ?si. pure_add_constraints s ls si ∧ t_compat si sx`);
val _ = print "\n";

val _ = print "t_compat_pure_add_constraints_2_typed=";
val _ = print_term (Parse.Term `
  !ls s sx.
  t_wfs s ∧
  pure_add_constraints s ls sx
  ⇒
  EVERY (\x,y. t_walkstar sx x = t_walkstar sx y) ls`);
val _ = print "\n";

val _ = print "pure_add_constraints_functional_typed=";
val _ = print_term (Parse.Term `
  !constraints s s' s''.
  t_wfs s ∧
  pure_add_constraints s constraints s' ∧
  pure_add_constraints s constraints s'' ⇒ s' = s''`);
val _ = print "\n";

val _ = print "pure_add_constraints_swap_lemma_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ∧
  pure_add_constraints s (a++b) sx
  ⇒
  ?si. pure_add_constraints s (b++a) si ∧
       t_compat si sx`);
val _ = print "\n";

val _ = print "pure_add_constraints_swap_typed=";
val _ = print_term (Parse.Term `
  t_wfs s ∧
  pure_add_constraints s (a++b) sx
  ⇒
  ?si. pure_add_constraints s (b++a) si ∧
       t_compat si sx ∧
       t_compat sx si`);
val _ = print "\n";
