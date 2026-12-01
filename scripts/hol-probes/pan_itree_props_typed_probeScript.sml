(* Typed captures for the pan_itreeProps theorems the itree port needs next:
   the ltree/div/trace_prefix laws (and, for completeness, the comp_ffi ones).
   The theory is built in the pinned CakeML tree; see scripts/hol-probes/README.md. *)
load "preamble";
load "pan_itreePropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open pan_itreePropsTheory;
open itreeTauTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "ltree_FUNPOW_Tau_typed" pan_itreePropsTheory.ltree_FUNPOW_Tau;
val _ = emit "ltree_not_Vis_typed" pan_itreePropsTheory.ltree_not_Vis;
val _ = emit "ltree_spin_typed" pan_itreePropsTheory.ltree_spin;
val _ = emit "comp_ffi_FUNPOW_Tau_typed" pan_itreePropsTheory.comp_ffi_FUNPOW_Tau;
val _ = emit "ltree_bind_typed" pan_itreePropsTheory.ltree_bind;
val _ = emit "comp_ffi_bind_typed" pan_itreePropsTheory.comp_ffi_bind;
val _ = emit "div_FUNPOW_Tau_typed" pan_itreePropsTheory.div_FUNPOW_Tau;
val _ = emit "ltree_div_bind_typed" pan_itreePropsTheory.ltree_div_bind;
val _ = emit "div_bind1_typed" pan_itreePropsTheory.div_bind1;
val _ = emit "div_bind2_typed" pan_itreePropsTheory.div_bind2;
val _ = emit "div_bind_cases_typed" pan_itreePropsTheory.div_bind_cases;
val _ = emit "div_imp_spin_typed" pan_itreePropsTheory.div_imp_spin;
val _ = emit "div_eq_ltree_spin_typed" pan_itreePropsTheory.div_eq_ltree_spin;
val _ = emit "nondiv_ltree_bind_lemma_typed"
  pan_itreePropsTheory.nondiv_ltree_bind_lemma;
val _ = emit "nondiv_ltree_bind_lemma_alt_typed"
  pan_itreePropsTheory.nondiv_ltree_bind_lemma';
val _ = emit "nondiv_INR_typed" pan_itreePropsTheory.nondiv_INR;
val _ = emit "lnil_def_typed" pan_itreePropsTheory.lnil_def;
val _ = emit "lnil_typed" pan_itreePropsTheory.lnil;
val _ = emit "trace_prefix_spin_typed" pan_itreePropsTheory.trace_prefix_spin;
val _ = emit "trace_prefix_bind_append_typed"
  pan_itreePropsTheory.trace_prefix_bind_append;
val _ = emit "trace_prefix_FUNPOW_Tau_typed"
  pan_itreePropsTheory.trace_prefix_FUNPOW_Tau;
val _ = emit "trace_prefix_bind_div_typed"
  pan_itreePropsTheory.trace_prefix_bind_div;
val _ = emit "trace_prefix0_spin_typed" pan_itreePropsTheory.trace_prefix0_spin;
val _ = emit "trace_prefix0_FUNPOW_Tau_typed"
  pan_itreePropsTheory.trace_prefix0_FUNPOW_Tau;
val _ = emit "itree_unfold_spin_typed" pan_itreePropsTheory.itree_unfold_spin;
val _ = emit "trace_eq_lemma_typed" pan_itreePropsTheory.trace_eq_lemma;
val _ = emit "trace_prefix0_eq_trace_prefix_typed"
  pan_itreePropsTheory.trace_prefix0_eq_trace_prefix;
