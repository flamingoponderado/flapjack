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

val _ = Parse.temp_thytype_abbrev
  ({Thy = "itreeTau", Name = "itree_rep"},
   ``:('a option) list -> ('e,'r) itree_el``, false);

val source_hol = case OS.Process.getEnv "FLAPJACK_HOL_PROBE_DIR" of
    SOME p => OS.Path.concat (OS.Path.dir (OS.Path.dir p), "HOL")
  | NONE => (case OS.Process.getEnv "HOL4" of
      SOME p => p
    | NONE => raise Fail ("FLAPJACK_HOL_PROBE_DIR or HOL4 is required"));

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_hol, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_text = source_text_of "src/coalgebras/itreeTauScript.sml";
val source_lines = String.fields (fn c => c = #"\n") source_text;

fun strip_leading s =
  Substring.string (Substring.dropl (fn c => c = #" " orelse c = #"\t")
    (Substring.full s));

fun decl_head line name kw =
  let
    val line' = strip_leading line
  in
    if not (String.isPrefix kw line') then NONE
    else
      let
        val rest = strip_leading (String.extract (line', String.size kw, NONE))
      in
        if String.isPrefix name rest andalso
           (String.size rest = String.size name orelse
            let val c = String.sub (rest, String.size name) in
              not (Char.isAlphaNum c) andalso c <> #"_"
            end)
        then SOME rest
        else NONE
      end
  end;

fun statement_of name =
  let
    fun scan [] = raise Fail ("missing declaration " ^ name)
      | scan (l :: rest) =
          (case decl_head l name "Theorem" of
             SOME _ => ("Proof", rest)
           | NONE => (case decl_head l name "Definition" of
                        SOME _ => ("End", rest)
                      | NONE => scan rest))
    val (stop, body) = scan source_lines
    fun take [] = []
      | take (l :: rest) =
          let val l' = strip_leading l in
            if String.isPrefix stop l' orelse
               (stop = "End" andalso String.isPrefix "Termination" l')
            then []
            else l :: take rest
          end
    val stmt = String.concatWith "\n" (take body)
  in
    if String.size stmt = 0 then raise Fail ("empty statement " ^ name)
    else stmt
  end;

fun expand_antiquot s =
  let
    fun go [] = []
      | go (#"^" :: #"f" :: rest) = #"f" :: go rest
      | go (c :: rest) = c :: go rest
  in String.implode (go (String.explode s)) end;

fun replay_source label name =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE (expand_antiquot (statement_of name))]);
   print "\n");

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

(* Local rep-level declarations are not exported to the theory DB; replay
   their source statements verbatim with show_types on. *)
val _ = replay_source "type_inhabited_typed" "type_inhabited";
val _ = replay_source "itree_rep_ok_itree_rep_typed" "itree_rep_ok_itree_rep";
val _ = replay_source "itree_abs_11_typed" "itree_abs_11";
val _ = replay_source "itree_rep_11_typed" "itree_rep_11";
val _ = replay_source "itree_rep_ok_Ret_typed" "itree_rep_ok_Ret";
val _ = replay_source "itree_rep_ok_Tau_typed" "itree_rep_ok_Tau";
val _ = replay_source "itree_rep_ok_Vis_typed" "itree_rep_ok_Vis";
val _ = replay_source "Ret_rep_11_typed" "Ret_rep_11";
val _ = replay_source "Tau_rep_11_typed" "Tau_rep_11";
val _ = replay_source "Vis_rep_11_typed" "Vis_rep_11";
val _ = replay_source "itree_distinct_lemma_typed" "itree_distinct_lemma";
val _ = replay_source "rep_exists_typed" "rep_exists";
val _ = replay_source "itree_rep_abs_itree_unfold_path_typed"
  "itree_rep_abs_itree_unfold_path";
val _ = replay_source "itree_unfold_bind_INR_typed" "itree_unfold_bind_INR";
val _ = replay_source "itree_wbisim_coind_upto_equiv_typed"
  "itree_wbisim_coind_upto_equiv";
val _ = replay_source "itree_wbisim_tau_eqn0_typed" "itree_wbisim_tau_eqn0";
val _ = replay_source "itree_bind_vis_tau_wbisim_typed"
  "itree_bind_vis_tau_wbisim";
val _ = replay_source "itree_iter_ret_tau_wbisim_typed"
  "itree_iter_ret_tau_wbisim"
