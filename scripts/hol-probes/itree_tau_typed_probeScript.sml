(* Typed captures for the HOL itree library declarations the Pancake itree
   port needs: the coinductive type's constructors and case/bisimulation
   laws (itreeTauTheory) and the bind/iter/strip_tau/wbisim laws.  The rep-level
   definitions (Ret_rep/Tau_rep/Vis_rep/path_ok/itree_rep_ok) are deleted from
   the theory export, so they are replayed from the pinned source text with
   show_types on.  See scripts/hol-probes/README.md for the build recipe. *)
load "preamble";
load "itreeTauTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open itreeTauTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

(* The rep-level definitions are deleted from the theory export, so their
   constants are fetched directly and replayed from the pinned source text
   with show_types on. *)
val repc = Term.prim_mk_const {Thy = "itreeTau", Name = "itree_rep"};
val absc = Term.prim_mk_const {Thy = "itreeTau", Name = "itree_abs"};
val retrepc = Term.prim_mk_const {Thy = "itreeTau", Name = "Ret_rep"};
val taurepc = Term.prim_mk_const {Thy = "itreeTau", Name = "Tau_rep"};
val visrepc = Term.prim_mk_const {Thy = "itreeTau", Name = "Vis_rep"};
val retc = Term.prim_mk_const {Thy = "itreeTau", Name = "Ret"};
val tauc = Term.prim_mk_const {Thy = "itreeTau", Name = "Tau"};
val visc = Term.prim_mk_const {Thy = "itreeTau", Name = "Vis"};
val unfoldpathc = Term.prim_mk_const {Thy = "itreeTau", Name = "itree_unfold_path"};
val pathokc = Term.prim_mk_const {Thy = "itreeTau", Name = "path_ok"};
val repokc = Term.prim_mk_const {Thy = "itreeTau", Name = "itree_rep_ok"};
val _ = List.app Parse.overload_on
  [("itree_rep", repc), ("itree_abs", absc), ("Ret_rep", retrepc),
   ("Tau_rep", taurepc), ("Vis_rep", visrepc), ("Ret", retc),
   ("Tau", tauc), ("Vis", visc), ("path_ok", pathokc),
   ("itree_rep_ok", repokc), ("itree_unfold_path", unfoldpathc)];

(* replay a source definition that is not exported from the theory DB *)
fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]); print "\n");

val _ = replay "path_ok_def_typed"
  "!(path :'a option list) (f :('a option list) -> ('e,'r) itree_el). \
   \ path_ok path f <=> \
   \ !(xs :'a option list) (y :'a option) (ys :'a option list). \
   \   path = xs ++ y::ys ==> \
   \   case f xs of Return _ => F | Silence => y = NONE | Event e => IS_SOME y";

val _ = replay "itree_rep_ok_def_typed"
  "!(f :('a option list) -> ('e,'r) itree_el). \
   \ itree_rep_ok f <=> !path. ~path_ok path f ==> f path = Silence";

val _ = replay "Ret_rep_def_typed"
  "!(x :'r). Ret_rep x = \(path :'a list). if path = [] then Return x else Silence";

val _ = replay "Tau_rep_def_typed"
  "!(f :('a option list) -> ('e,'r) itree_el). \
   \ Tau_rep f = \(path :'a option list). \
   \   case path of [] => Silence | NONE::rest => f rest | SOME a::rest => Silence";

val _ = replay "Vis_rep_def_typed"
  "!(e :'e) (g :'a -> 'a option list -> ('e,'r) itree_el). \
   \ Vis_rep e g = \(path :'a option list). \
   \   case path of [] => Event e | NONE::rest => Silence | SOME a::rest => g a rest";

val _ = replay "itree_unfold_path_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) (seed :'seed) (rest :'a option list) (n :'a). (itree_unfold_path f seed ([] :'a option list) = case f seed of Ret' r => Return r | Tau' s => Silence | Vis' e g => Event e) /\\ (itree_unfold_path f seed (NONE::rest) = case f seed of Ret' r => Silence | Tau' s => itree_unfold_path f s rest | Vis' e g => Silence) /\\ (itree_unfold_path f seed (SOME n::rest) = case f seed of Ret' r => Silence | Tau' s => Silence | Vis' e g => itree_unfold_path f (g n) rest)";

val _ = replay "Ret_def_typed" "!(x :'r). Ret x = itree_abs (Ret_rep x)";
val _ = replay "Tau_def_typed"
  "!(t :('a,'e,'r) itree). Tau t = itree_abs (Tau_rep (itree_rep t))";
val _ = replay "Vis_def_typed"
  "!(e :'e) (g :'a -> ('a,'e,'r) itree). \
   \ Vis e g = itree_abs (Vis_rep e (itree_rep o g))";

val _ = emit "Ret_11_typed" itreeTauTheory.Ret_11;
val _ = emit "Tau_11_typed" itreeTauTheory.Tau_11;
val _ = emit "Vis_11_typed" itreeTauTheory.Vis_11;
val _ = emit "itree_11_typed" itreeTauTheory.itree_11;
val _ = emit "itree_distinct_typed" itreeTauTheory.itree_distinct;
val _ = emit "itree_cases_typed" itreeTauTheory.itree_cases;
val _ = emit "itree_CASE_typed" itreeTauTheory.itree_CASE;
val _ = emit "itree_CASE_eq_typed" itreeTauTheory.itree_CASE_eq;
val _ = emit "itree_unfold_typed" itreeTauTheory.itree_unfold;
val _ = emit "itree_bisimulation_typed" itreeTauTheory.itree_bisimulation;
val _ = emit "itree_strong_bisimulation_typed" itreeTauTheory.itree_strong_bisimulation;
val _ = emit "itree_bind_def_typed" itreeTauTheory.itree_bind_def;
val _ = emit "itree_bind_thm_typed" itreeTauTheory.itree_bind_thm;
val _ = emit "itree_bind_right_identity_typed" itreeTauTheory.itree_bind_right_identity;
val _ = emit "itree_bind_assoc_typed" itreeTauTheory.itree_bind_assoc;
val _ = emit "itree_iter_def_typed" itreeTauTheory.itree_iter_def;
val _ = emit "itree_iter_thm_typed" itreeTauTheory.itree_iter_thm;
val _ = emit "strip_tau_rules_typed" itreeTauTheory.strip_tau_rules;
val _ = emit "strip_tau_simps_typed" itreeTauTheory.strip_tau_simps;
val _ = emit "strip_tau_simps2_typed" itreeTauTheory.strip_tau_simps2;
val _ = emit "strip_tau_simps3_typed" itreeTauTheory.strip_tau_simps3;
val _ = emit "strip_tau_inj_typed" itreeTauTheory.strip_tau_inj;
val _ = emit "itree_wbisim_coind_typed" itreeTauTheory.itree_wbisim_coind;
val _ = emit "itree_wbisim_refl_typed" itreeTauTheory.itree_wbisim_refl;
val _ = emit "itree_wbisim_sym_typed" itreeTauTheory.itree_wbisim_sym;
val _ = emit "itree_wbisim_trans_typed" itreeTauTheory.itree_wbisim_trans;
val _ = emit "itree_wbisim_tau_eq_typed" itreeTauTheory.itree_wbisim_tau_eq;
val _ = emit "itree_wbisim_strip_tau_typed" itreeTauTheory.itree_wbisim_strip_tau;
val _ = emit "itree_bind_resp_wbisim_typed" itreeTauTheory.itree_bind_resp_wbisim;
val _ = emit "itree_iter_resp_wbisim_typed" itreeTauTheory.itree_iter_resp_wbisim;
val _ = emit "spin_typed" itreeTauTheory.spin;
val _ = emit "strip_tau_spin_typed" itreeTauTheory.strip_tau_spin;
val _ = emit "spin_strip_tau_typed" itreeTauTheory.spin_strip_tau;
val _ = emit "Tau_INJ_typed" itreeTauTheory.Tau_INJ;
val _ = emit "strip_tau_FUNPOW_typed" itreeTauTheory.strip_tau_FUNPOW;
val _ = emit "FUNPOW_Tau_bind_typed" itreeTauTheory.FUNPOW_Tau_bind;
val _ = emit "spin_bind_typed" itreeTauTheory.spin_bind;
val _ = emit "spin_FUNPOW_Tau_typed" itreeTauTheory.spin_FUNPOW_Tau;
val _ = emit "untau_def_typed" itreeTauTheory.untau_def;
val _ = emit "untau_spin_typed" itreeTauTheory.untau_spin;
val _ = emit "untau_IMP_wbisim_typed" itreeTauTheory.untau_IMP_wbisim;
val _ = emit "wbisim_IMP_untau_typed" itreeTauTheory.wbisim_IMP_untau;
val _ = emit "itree_coind_upto_taus_typed" itreeTauTheory.itree_coind_upto_taus;
val _ = emit "cyclic_weak_bisim_upfrom_abs_typed"
  itreeTauTheory.cyclic_weak_bisim_upfrom_abs;
val _ = emit "itree_CASE_elim_typed" itreeTauTheory.itree_CASE_elim;
val _ = emit "itree_CASE_cong_typed" itreeTauTheory.itree_CASE_cong;
val _ = emit "datatype_itree_typed" itreeTauTheory.datatype_itree;
val _ = emit "itree_loop_def_typed" itreeTauTheory.itree_loop_def;
val _ = emit "wbisim_functional_mono_typed" itreeTauTheory.wbisim_functional_mono;
val _ = emit "wbisim_functional_cancel_typed" itreeTauTheory.wbisim_functional_cancel;
val _ = emit "wbisim_functional_gfp_typed" itreeTauTheory.wbisim_functional_gfp;
val _ = emit "itree_wbisim_strong_coind_typed" itreeTauTheory.itree_wbisim_strong_coind;
val _ = emit "itree_wbisim_coind_upto_typed" itreeTauTheory.itree_wbisim_coind_upto;
val _ = emit "itree_wbisim_coind_upto_prime_typed" itreeTauTheory.itree_wbisim_coind_upto';
val _ = emit "itree_wbisim_vis_typed" itreeTauTheory.itree_wbisim_vis;
val _ = emit "itree_wbisim_vis_vis_typed" itreeTauTheory.itree_wbisim_vis_vis;
val _ = emit "itree_wbisim_tau_typed" itreeTauTheory.itree_wbisim_tau;
val _ = emit "itree_wbisim_tau_eqn_typed" itreeTauTheory.itree_wbisim_tau_eqn;
val _ = emit "itree_wbisim_strip_tau_sym_typed" itreeTauTheory.itree_wbisim_strip_tau_sym;
val _ = emit "itree_wbisim_strip_tau_Ret_typed" itreeTauTheory.itree_wbisim_strip_tau_Ret;
val _ = emit "itree_wbisim_strip_tau_Vis_typed" itreeTauTheory.itree_wbisim_strip_tau_Vis;
val _ = emit "itree_bind_ret_inv_typed" itreeTauTheory.itree_bind_ret_inv;
val _ = emit "itree_bind_strip_tau_wbisim_typed"
  itreeTauTheory.itree_bind_strip_tau_wbisim;
val _ = emit "itree_bind_vis_strip_tau_typed" itreeTauTheory.itree_bind_vis_strip_tau;
val _ = emit "itree_bind_resp_t_wbisim_typed" itreeTauTheory.itree_bind_resp_t_wbisim;
val _ = emit "itree_bind_resp_k_wbisim_typed" itreeTauTheory.itree_bind_resp_k_wbisim;
val _ = emit "itree_iter_seed_wbisim_typed" itreeTauTheory.itree_iter_seed_wbisim;
val _ = emit "itree_iter_body_seed_wbisim_typed" itreeTauTheory.itree_iter_body_seed_wbisim;
val _ = emit "after_taus_FUNPOW_TauL_typed" itreeTauTheory.after_taus_FUNPOW_TauL;
val _ = emit "after_taus_FUNPOW_TauR_typed" itreeTauTheory.after_taus_FUNPOW_TauR;
val _ = emit "upto_taus_func_def_typed" itreeTauTheory.upto_taus_func_def;
val _ = emit "upto_taus_compatible_typed" itreeTauTheory.upto_taus_compatible;
val _ = emit "FUNPOW_Tau_neq_typed" itreeTauTheory.FUNPOW_Tau_neq;
val _ = emit "FUNPOW_Tau_neq2_typed" itreeTauTheory.FUNPOW_Tau_neq2;
val _ = emit "FUNPOW_Tau_wbisim_typed" itreeTauTheory.FUNPOW_Tau_wbisim;
val _ = emit "FUNPOW_Tau_wbisim_intro_typed" itreeTauTheory.FUNPOW_Tau_wbisim_intro;
val _ = emit "strip_tau_vis_wbisim_typed" itreeTauTheory.strip_tau_vis_wbisim;
val _ = emit "itree_wbisim_Ret_FUNPOW_typed" itreeTauTheory.itree_wbisim_Ret_FUNPOW;
val _ = emit "FUNPOW_Tau_imp_wbisim_typed" itreeTauTheory.FUNPOW_Tau_imp_wbisim;
val _ = emit "itree_wbisim_Vis_FUNPOW_typed" itreeTauTheory.itree_wbisim_Vis_FUNPOW;
val _ = emit "wbisim_FUNPOW_Tau_typed" itreeTauTheory.wbisim_FUNPOW_Tau;
val _ = emit "strip_tau_FUNPOW_cancel_typed" itreeTauTheory.strip_tau_FUNPOW_cancel;
val _ = emit "FUNPOW_Tau_Vis_eq_typed" itreeTauTheory.FUNPOW_Tau_Vis_eq;
val _ = emit "FUNPOW_Tau_Ret_eq_typed" itreeTauTheory.FUNPOW_Tau_Ret_eq;
val _ = emit "wbisim_spin_eq_typed" itreeTauTheory.wbisim_spin_eq;
val _ = emit "strip_tau_FUNPOW_strip_tau_typed"
  itreeTauTheory.strip_tau_FUNPOW_strip_tau;
val _ = emit "FUNPOW_Ret_spin_F_typed" itreeTauTheory.FUNPOW_Ret_spin_F;
val _ = emit "FUNPOW_Vis_spin_F_typed" itreeTauTheory.FUNPOW_Vis_spin_F;
val _ = emit "FUNPOW_Tau_SUC_cyclic_spin_typed" itreeTauTheory.FUNPOW_Tau_SUC_cyclic_spin;
val _ = emit "FUNPOW_Tau_abs_cyclic_spin_typed" itreeTauTheory.FUNPOW_Tau_abs_cyclic_spin;
val _ = emit "itree_wbisim_strip_tau_cases_typed"
  itreeTauTheory.itree_wbisim_strip_tau_cases;
val _ = emit "after_taus_itree_strong_bisim_spin_spin_typed"
  itreeTauTheory.after_taus_itree_strong_bisim_spin_spin;
val _ = emit "after_taus_itree_strong_bisim_strip_tau_typed"
  itreeTauTheory.after_taus_itree_strong_bisim_strip_tau;
val _ = emit "after_taus_itree_wbisim_spin_spin_typed"
  itreeTauTheory.after_taus_itree_wbisim_spin_spin;
val _ = emit "after_taus_itree_wbisim_itree_wbisim_typed"
  itreeTauTheory.after_taus_itree_wbisim_itree_wbisim;
val _ = emit "after_taus_rules_typed" itreeTauTheory.after_taus_rules;
val _ = emit "wbisim_functional_def_typed" itreeTauTheory.wbisim_functional_def;
val _ = emit "itree_el_thm_typed" itreeTauTheory.itree_el_thm;
val _ = emit "itree_wbisim_rules_typed" itreeTauTheory.itree_wbisim_rules;
val _ = emit "strong_bisim_upfrom_abs_rules_typed"
  itreeTauTheory.strong_bisim_upfrom_abs_rules;
val _ = emit "strong_bisim_upfrom_abs_coind_typed"
  itreeTauTheory.strong_bisim_upfrom_abs_coind;
val _ = emit "strong_bisim_upfrom_abs_FUNPOW_Tau_typed"
  itreeTauTheory.strong_bisim_upfrom_abs_FUNPOW_Tau;
val _ = emit "strong_bisim_upfrom_abs_FUNPOW_Tau_SUC_abs_typed"
  itreeTauTheory.strong_bisim_upfrom_abs_FUNPOW_Tau_SUC_abs;
val _ = emit "strong_bisim_upfrom_abs_strong_typed"
  itreeTauTheory.strong_bisim_upfrom_abs_strong;
val _ = emit "cyclic_strong_bisim_upfrom_abs_typed"
  itreeTauTheory.cyclic_strong_bisim_upfrom_abs;
val _ = emit "strong_bisim_upfrom_abs_strong_bind_typed"
  itreeTauTheory.strong_bisim_upfrom_abs_strong_bind;
val _ = emit "cyclic_strong_bisim_upfrom_abs_strong_upfrom_typed"
  itreeTauTheory.cyclic_strong_bisim_upfrom_abs_strong_upfrom;
val _ = emit "itree_strong_bisim_upfrom_abs_typed"
  itreeTauTheory.itree_strong_bisim_upfrom_abs;
val _ = emit "weak_bisim_upfrom_abs_rules_typed"
  itreeTauTheory.weak_bisim_upfrom_abs_rules;
val _ = emit "weak_bisim_upfrom_abs_coind_typed"
  itreeTauTheory.weak_bisim_upfrom_abs_coind;
val _ = emit "weak_bisim_upfrom_abs_spin_typed"
  itreeTauTheory.weak_bisim_upfrom_abs_spin;
val _ = emit "weak_bisim_upfrom_abs_tauL_typed"
  itreeTauTheory.weak_bisim_upfrom_abs_tauL;
val _ = emit "weak_bisim_upfrom_abs_tauR_typed"
  itreeTauTheory.weak_bisim_upfrom_abs_tauR;
val _ = emit "weak_bisim_upfrom_cyclic_abs_FUNPOW_Tau_typed"
  itreeTauTheory.weak_bisim_upfrom_cyclic_abs_FUNPOW_Tau;
val _ = emit "weak_bisim_upfrom_abs_wbisim_bind_typed"
  itreeTauTheory.weak_bisim_upfrom_abs_wbisim_bind;
val _ = emit "itree_wbisim_weak_upfrom_abs_typed"
  itreeTauTheory.itree_wbisim_weak_upfrom_abs;
val _ = emit "weak_bisim_upfrom_weak_abs_typed"
  itreeTauTheory.weak_bisim_upfrom_weak_abs;
val _ = emit "cyclic_weak_bisim_upfrom_abs_weak_upfrom_typed"
  itreeTauTheory.cyclic_weak_bisim_upfrom_abs_weak_upfrom;
val _ = emit "itree_wbisim_weak_bisim_upfrom_abs_typed"
  itreeTauTheory.itree_wbisim_weak_bisim_upfrom_abs;

fun emitDatatype label ty =
  let
    val cs = TypeBase.constructors_of ty
    val parts = List.map (fn c =>
      let val (n, t) = dest_const c
      in n ^ ":" ^ type_to_string t end) cs
  in
    print (label ^ "=");
    print (String.concatWith "; " parts);
    print "\n"
  end;

val _ = emitDatatype "itree_el_typed" ``:('e,'r) itreeTau$itree_el``;
val _ = emitDatatype "itree_next_typed" ``:('a,'e,'r,'seed) itreeTau$itree_next``;

fun showTerm label tm = (print (label ^ "="); print_term tm; print "\n");

(* Local rep-level declarations are not exported to the theory DB; replay
   their source statements with show_types on. *)
val _ = showTerm "type_inhabited_typed"
  ``?(f :('a option list) -> ('e,'r) itree_el). itree_rep_ok f``;
val _ = showTerm "itree_rep_ok_itree_rep_typed"
  ``!(t :('a,'e,'r) itree). itree_rep_ok (itree_rep t)``;
val _ = showTerm "itree_abs_11_typed"
  ``itree_rep_ok (r1 :('a option list) -> ('e,'r) itree_el) /\
     itree_rep_ok (r2 :('a option list) -> ('e,'r) itree_el) ==>
     (itree_abs r1 = itree_abs r2 <=> r1 = r2)``;
val _ = showTerm "itree_rep_11_typed"
  ``(itree_rep (t1 :('a,'e,'r) itree) = itree_rep (t2 :('a,'e,'r) itree)) =
     (t1 = t2)``;
val _ = showTerm "itree_rep_ok_Ret_typed"
  ``!(x :'r). itree_rep_ok (Ret_rep x : ('a option list) -> ('e,'r) itree_el)``;
val _ = showTerm "itree_rep_ok_Tau_typed"
  ``!(f :('a option list) -> ('e,'r) itree_el).
     itree_rep_ok f ==> itree_rep_ok (Tau_rep f)``;
val _ = showTerm "itree_rep_ok_Vis_typed"
  ``!(a :'a) (g :'a -> 'a option list -> ('e,'r) itree_el).
     (!(a :'a). itree_rep_ok (g a)) ==>
     itree_rep_ok (Vis_rep (e :'e) g)``;
val _ = showTerm "Ret_rep_11_typed"
  ``!(x :'r) (y :'r). Ret_rep x = Ret_rep y <=> x = y``;
val _ = showTerm "Tau_rep_11_typed"
  ``!(x :('a option list) -> ('e,'r) itree_el)
     (y :('a option list) -> ('e,'r) itree_el).
     Tau_rep x = Tau_rep y <=> x = y``;
val _ = showTerm "Vis_rep_11_typed"
  ``!(x :'e) (y :'e)
     (g :'a -> 'a option list -> ('e,'r) itree_el)
     (g' :'a -> 'a option list -> ('e,'r) itree_el).
     Vis_rep x g = Vis_rep y g' <=> x = y /\ g = g'``;
val _ = showTerm "itree_distinct_lemma_typed"
  ``ALL_DISTINCT [Ret (x :'r) :('a,'e,'r) itree;
     Tau (t :('a,'e,'r) itree);
     Vis (e :'e) (g :'a -> ('a,'e,'r) itree) :('a,'e,'r) itree]``;
val _ = showTerm "rep_exists_typed"
  ``itree_rep_ok (f :('a option list) -> ('e,'r) itree_el) ==>
     (? (x :'r). f = Ret_rep x) \/
     (? (u :('a option list) -> ('e,'r) itree_el).
        f = Tau_rep u /\ itree_rep_ok u) \/
     ? (a :'e) (g :'a -> 'a option list -> ('e,'r) itree_el).
       f = Vis_rep a g /\ ! (v :'a). itree_rep_ok (g v)``;
val _ = showTerm "itree_rep_abs_itree_unfold_path_typed"
  ``itree_rep (itree_abs (itree_unfold_path
     (f :'seed -> ('a,'e,'r,'seed) itree_next) (s :'seed))) =
     itree_unfold_path f s``;
val _ = showTerm "itree_unfold_bind_INR_typed"
  ``itree_unfold
     (\(x :('a,'e,'d) itree + ('a,'e,'q) itree).
       case x of
         INL (Ret (r :'d)) =>
           itree_CASE ((k :'d -> ('a,'e,'q) itree) r) (\ (s :'q). Ret' s)
             (\ (t :('a,'e,'q) itree). Tau' (INR t))
             (\ (e :'e) (g :'a -> ('a,'e,'q) itree). Vis' e (INR o g))
       | INL (Tau (t :('a,'e,'d) itree)) => Tau' (INL t)
       | INL (Vis (e :'e) (g :'a -> ('a,'e,'d) itree)) =>
           Vis' e (INL o g)
       | INR (Ret (r' :'q)) => Ret' r'
       | INR (Tau (t' :('a,'e,'q) itree)) => Tau' (INR t')
       | INR (Vis (e' :'e) (g' :'a -> ('a,'e,'q) itree)) =>
           Vis' e' (INR o g'))
     (INR (u :('a,'e,'q) itree)) = u``;
val _ = showTerm "itree_wbisim_coind_upto_equiv_typed"
  ``!(R :('a,'e,'r) itree -> ('a,'e,'r) itree -> bool)
     (t :('a,'e,'r) itree) (t' :('a,'e,'r) itree).
     itree_wbisim t t' ==>
     (? (t2 :('a,'e,'r) itree) (t3 :('a,'e,'r) itree).
        t = Tau t2 /\ t' = Tau t3 /\ (R t2 t3 \/ itree_wbisim t2 t3)) \/
     (? (e :'e) (k :'a -> ('a,'e,'r) itree)
           (k' :'a -> ('a,'e,'r) itree).
        strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\
        ! (r :'a). R (k r) (k' r) \/ itree_wbisim (k r) (k' r)) \/
     ? (r :'r). strip_tau t (Ret r) /\ strip_tau t' (Ret r)``;
val _ = showTerm "itree_wbisim_tau_eqn0_typed"
  ``!(t :('a,'e,'r) itree) (t' :('a,'e,'r) itree).
     (? (t0 :('a,'e,'r) itree). t = Tau t0 /\ itree_wbisim t0 t') ==>
     itree_wbisim t t'``;
val _ = showTerm "itree_bind_vis_tau_wbisim_typed"
  ``itree_wbisim (Vis (a :'e) (g :'a -> ('a,'e,'d) itree))
     (Tau (u :('a,'e,'d) itree)) ==>
     ? (e :'e) (k' :'a -> ('a,'e,'q) itree)
         (k'' :'a -> ('a,'e,'q) itree).
       strip_tau (itree_bind (Vis a g) (k :'d -> ('a,'e,'q) itree))
         (Vis e k') /\
       strip_tau (itree_bind (Tau u) k) (Vis e k'') /\
       ! (r :'a). (? (t1 :('a,'e,'d) itree) (t2 :('a,'e,'d) itree).
           itree_wbisim t1 t2 /\ k' r = itree_bind t1 k /\
           k'' r = itree_bind t2 k) \/
         itree_wbisim (k' r) (k'' r)``;
val _ = showTerm "itree_iter_ret_tau_wbisim_typed"
  ``itcb1 = (\(x :'x + 'y). case x of INL a =>
       Tau (itree_iter (k1 :'x -> ('a,'e,'x + 'y) itree) a) | INR b => Ret b) /\
     itcb2 = (\(x :'x + 'y). case x of INL a =>
       Tau (itree_iter (k2 :'x -> ('a,'e,'x + 'y) itree) a) | INR b => Ret b) /\
     itree_wbisim (Ret (x :'x + 'y)) (Tau (u :('a,'e,'x + 'y) itree)) /\
     (!(r :'x). itree_wbisim (k1 r) (k2 r)) ==>
     (? (t2 :('a,'e,'y) itree) (t3 :('a,'e,'y) itree).
        itree_bind (Ret x) (itcb1 :('x + 'y) -> ('a,'e,'y) itree) = Tau t2 /\
        itree_bind (Tau u) (itcb2 :('x + 'y) -> ('a,'e,'y) itree) = Tau t3 /\
        ((? (sa :('a,'e,'x + 'y) itree) (sb :('a,'e,'x + 'y) itree).
            itree_wbisim sa sb /\
            t2 = itree_bind sa itcb1 /\ t3 = itree_bind sb itcb2) \/
          itree_wbisim t2 t3)) \/
     (? (e :'e) (k :'a -> ('a,'e,'y) itree)
           (k' :'a -> ('a,'e,'y) itree).
        strip_tau (itree_bind (Ret x) itcb1) (Vis e k) /\
        strip_tau (itree_bind (Tau u) itcb2) (Vis e k') /\
        ! (r :'a). (? (sa :('a,'e,'x + 'y) itree) (sb :('a,'e,'x + 'y) itree).
            itree_wbisim sa sb /\
            k r = itree_bind sa itcb1 /\ k' r = itree_bind sb itcb2) \/
          itree_wbisim (k r) (k' r)) \/
     ? (r :'y). strip_tau (itree_bind (Ret x) itcb1) (Ret r) /\
       strip_tau (itree_bind (Tau u) itcb2) (Ret r)``
