(* Typed source-statement captures for envRelScript.sml definitions. *)
load "preamble";
load "envRelTheory";
open HolKernel Parse boolLib bossLib;
open preamble envRelTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_env_rel_defs_probe";

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val _ = show "tscheme_approx_def_typed" envRelTheory.tscheme_approx_def;
val _ = show "env_rel_sound_def_typed" envRelTheory.env_rel_sound_def;
val _ = show "env_rel_complete_def_typed" envRelTheory.env_rel_complete_def;
val _ = show "env_rel_def_typed" envRelTheory.env_rel_def;
