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

val s = ``s:'ffi state``;
val s' = ``s':'ffi state``;

fun replay label text =
  let
    fun scan [] acc cur =
          List.rev (QUOTE (String.implode (List.rev cur)) :: acc)
      | scan (#"^" :: #"s" :: #"'" :: rest) acc cur =
          scan rest
            (ANTIQUOTE s' :: QUOTE (String.implode (List.rev cur)) :: acc) []
      | scan (#"^" :: #"s" :: rest) acc cur =
          scan rest
            (ANTIQUOTE s :: QUOTE (String.implode (List.rev cur)) :: acc) []
      | scan (c :: rest) acc cur = scan rest acc (c :: cur)
  in
    (print (label ^ "=");
     print_term (Parse.Term (scan (String.explode text) [] []));
     print "\n")
  end;

val _ = replay "big_unclocked_unchanged_typed"
  "(∀ck env ^s e r1. \
   \   evaluate ck env s e r1 ⇒ \
   \   ck = F \
   \   ⇒ \
   \   SND r1 ≠ Rerr (Rabort Rtimeout_error) ∧ \
   \   s.clock = (FST r1).clock) ∧ \
   \ (∀ck env ^s es r1. \
   \   evaluate_list ck env s es r1 ⇒ \
   \   ck = F \
   \   ⇒ \
   \   SND r1 ≠ Rerr (Rabort Rtimeout_error) ∧ \
   \   s.clock = (FST r1).clock) ∧ \
   \ (∀ck env ^s v pes err_v r1. \
   \   evaluate_match ck env s v pes err_v r1 ⇒ \
   \   ck = F \
   \   ⇒ \
   \   SND r1 ≠ Rerr (Rabort Rtimeout_error) ∧ \
   \   s.clock = (FST r1).clock)";
val _ = replay "lemma_typed"
  "((s with clock := c) with <| refs := r; ffi := io |>) = \
   \ s with <| clock := c; refs := r; ffi := io |>";
val _ = emit "with_clock_refs_typed" "with_clock_refs";
val _ = emit "big_unclocked_ignore_typed" "big_unclocked_ignore";
val _ = replay "with_clock_with_clock_typed"
  "(s with clock := a) with clock := b = (s with clock := b)";
val _ = emit "big_unclocked_typed" "big_unclocked";
val _ = emit "add_to_counter_typed" "add_to_counter";
val _ = replay "with_clock_clock_typed"
  "(s with clock := a).clock = a";
val _ = replay "add_clock_typed"
  "(∀ck env ^s e r1. \
   \   evaluate ck env s e r1 ⇒ \
   \   !s' r'. \
   \     (r1 = (s',r')) ∧ \
   \     (ck = F) ⇒ \
   \     ∃c. evaluate T env (s with clock := c) e (s' with clock := 0,r')) ∧ \
   \ (∀ck env ^s es r1. \
   \   evaluate_list ck env s es r1 ⇒ \
   \   !s' r'. \
   \     (r1 = (s',r')) ∧ \
   \     (ck = F) ⇒ \
   \     ∃c. evaluate_list T env (s with clock := c) es (s' with clock := 0,r')) ∧ \
   \ (∀ck env ^s v pes err_v r1. \
   \   evaluate_match ck env s v pes err_v r1 ⇒ \
   \   !s' r'. \
   \     (r1 = (s',r')) ∧ \
   \     (ck = F) ⇒ \
   \     ∃c. evaluate_match T env (s with clock := c) v pes err_v (s' with clock := 0,r'))";
val _ = replay "clock_monotone_typed"
  "(∀ck env ^s e r1. \
   \   evaluate ck env s e r1 ⇒ \
   \   !s' r'. \
   \     (r1 = (s',r')) ∧ \
   \     (ck = T) ⇒ \
   \     (s'.clock ≤ s.clock)) ∧ \
   \ (∀ck env ^s es r1. \
   \   evaluate_list ck env s es r1 ⇒ \
   \   !s' r'. \
   \     (r1 = (s',r')) ∧ \
   \     (ck = T) ⇒ \
   \     (s'.clock ≤ s.clock)) ∧ \
   \ (∀ck env ^s v pes err_v r1. \
   \   evaluate_match ck env s v pes err_v r1 ⇒ \
   \   !s' r'. \
   \     (r1 = (s',r')) ∧ \
   \     (ck = T) ⇒ \
   \     (s'.clock ≤ s.clock))";
val _ = replay "with_same_clock_typed"
  "(s with clock := s.clock) = s";
val _ = emit "big_clocked_unclocked_equiv_typed"
  "big_clocked_unclocked_equiv";
val _ = emit "big_clocked_unclocked_equiv_list_typed"
  "big_clocked_unclocked_equiv_list";
(* Remaining bigClock declarations: local helpers replayed with inferred types,
   exported theorems emitted from bigClockTheory. *)
val _ = replay "wf_lem_typed"
  "WF (($< :(num->num->bool)) LEX measure exp_size)";
val wf_lem_probe = prove(
  ``WF (($< :(num->num->bool)) LEX measure exp_size)``,
  rw [] \\ match_mp_tac WF_LEX \\ rw [prim_recTheory.WF_LESS]);
val ind_probe = SIMP_RULE (srw_ss()) [wf_lem_probe]
  (Q.ISPEC `(($< :(num->num->bool)) LEX measure exp_size)` WF_INDUCTION_THM);
val _ = show "ind_typed" ind_probe;
val _ = replay "eval_list_total_typed"
  "∀^s env l i count'. \
   \ (∀p_1 p_2. \
   \    p_1 < count' ∨ p_1 = count' ∧ exp_size p_2 < exp_size (Con i l) ⇒ \
   \    ∀^s' env'. \
   \   ∃s1 r1. \
   \     evaluate T env' (s' with clock := p_1) p_2 (s1,r1)) \
   \ ⇒ \
   \ ?s2 r2. evaluate_list T env (s with clock := count') l (s2,r2)";
val _ = replay "eval_list_total_app_typed"
  "∀^s env es i count'. \
   \ (∀p_1 p_2. \
   \    p_1 < count' ∨ p_1 = count' ∧ exp_size p_2 < exp_size (App op es) ⇒ \
   \    ∀^s' env'. \
   \   ∃s1 r1. \
   \     evaluate T env' (s' with clock := p_1) p_2 (s1,r1)) \
   \ ⇒ \
   \ ?s2 r2. evaluate_list T env (s with clock := count') es (s2,r2)";
val _ = replay "eval_match_total_typed"
  "∀^s env l i count' v err_v. \
   \ (∀p_1 p_2. \
   \    p_1 < count' ∨ p_1 = count' ∧ exp_size p_2 < exp_size (Mat e' l) ⇒ \
   \    ∀^s env. \
   \   ∃s' r. \
   \     evaluate T env (s with clock := p_1) p_2 (s',r)) ∧ \
   \ s.clock ≤ count' \
   \ ⇒ \
   \ ?s2 r2. evaluate_match T env s v l err_v (s2,r2)";
val _ = replay "eval_handle_total_typed"
  "∀env ^s l i count' v err_v. \
   \   (∀p_1 p_2. \
   \      p_1 < count' ∨ p_1 = count' ∧ \
   \      exp_size p_2 < exp_size e' + (list_size (pair_size pat_size exp_size) l + 1) ⇒ \
   \      ∀^s env. \
   \     ∃s' r. \
   \       evaluate T env (s with clock := p_1) p_2 (s',r)) ∧ \
   \   s.clock ≤ count' \
   \   ⇒ \
   \   ?s2 r2. evaluate_match T env s v l err_v (s2,r2)";
val _ = replay "evaluate_raise_empty_ctor_typed"
  "!ck s env x cn. \
   \ ?err. evaluate ck env s (Raise (Con cn [])) (s, Rerr err)";
val _ = replay "big_clocked_total_lem_typed"
  "!count_e env s. \
   \ ∃s' r. evaluate T env (s with clock := FST count_e) (SND count_e) (s', r)";
val _ = emit "big_clocked_total_typed" "big_clocked_total";
val _ = emit "big_clocked_list_total_typed" "big_clocked_list_total";
val _ = emit "big_clocked_timeout_0_typed" "big_clocked_timeout_0";
val _ = emit "big_clocked_unclocked_equiv_timeout_typed"
  "big_clocked_unclocked_equiv_timeout";
val _ = emit "sub_from_counter_typed" "sub_from_counter";
val _ = emit "clocked_min_counter_typed" "clocked_min_counter";
val _ = emit "clocked_min_counter_list_typed" "clocked_min_counter_list";
val _ = emit "big_clocked_to_unclocked_typed" "big_clocked_to_unclocked";
val _ = emit "big_clocked_to_unclocked_list_typed" "big_clocked_to_unclocked_list";
val _ = replay "evaluate_decs_clocked_to_unclocked_lemma_typed"
  "(∀ck env (st:'ffi semanticPrimitives$state) d res. \
   \   evaluate_dec ck env st d res ⇒ ck ∧ \
   \   SND res ≠ Rerr (Rabort Rtimeout_error) \
   \ ⇒ ∀c. evaluate_dec F env (st with clock := c) d \
   \         (FST res with clock := c, SND res)) ∧ \
   \ (∀ck env (st:'ffi semanticPrimitives$state) ds res. \
   \   evaluate_decs ck env st ds res ⇒ ck ∧ \
   \   SND res ≠ Rerr (Rabort Rtimeout_error) \
   \ ⇒ ∀c. evaluate_decs F env (st with clock := c) ds \
   \         (FST res with clock := c, SND res))";
val _ = emit "evaluate_decs_clocked_to_unclocked_typed"
  "evaluate_decs_clocked_to_unclocked";
val _ = replay "evaluate_decs_add_to_clock_lemma_typed"
  "(∀ck env (st:'ffi semanticPrimitives$state) d res. \
   \   evaluate_dec ck env st d res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error) \
   \ ⇒ ∀extra. evaluate_dec T env (st with clock := st.clock + extra) d \
   \         (FST res with clock := (FST res).clock + extra, SND res)) ∧ \
   \ (∀ck env (st:'ffi semanticPrimitives$state) ds res. \
   \   evaluate_decs ck env st ds res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error) \
   \ ⇒ ∀extra. evaluate_decs T env (st with clock := st.clock + extra) ds \
   \         (FST res with clock := (FST res).clock + extra, SND res))";
val _ = emit "evaluate_decs_add_to_clock_typed" "evaluate_decs_add_to_clock";
val _ = replay "evaluate_decs_clock_mono_lemma_typed"
  "(∀ck env (st:'ffi semanticPrimitives$state) d res. \
   \   evaluate_dec ck env st d res ⇒ ck ⇒ (FST res).clock ≤ st.clock) ∧ \
   \ (∀ck env (st:'ffi semanticPrimitives$state) ds res. \
   \   evaluate_decs ck env st ds res ⇒ ck ⇒ (FST res).clock ≤ st.clock)";
val _ = emit "evaluate_decs_clock_mono_typed" "evaluate_decs_clock_mono";
val _ = replay "evaluate_decs_min_clock_lemma_typed"
  "(∀ck env (st:'ffi semanticPrimitives$state) d res. \
   \   evaluate_dec ck env st d res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error) ⇒ \
   \   ∀c. c ≤ st.clock ∧ c ≤ (FST res).clock \
   \ ⇒ evaluate_dec T env (st with clock := st.clock - c) d \
   \         (FST res with clock := (FST res).clock - c, SND res)) ∧ \
   \ (∀ck env (st:'ffi semanticPrimitives$state) ds res. \
   \   evaluate_decs ck env st ds res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error) ⇒ \
   \   ∀c. c ≤ st.clock ∧ c ≤ (FST res).clock \
   \ ⇒ evaluate_decs T env (st with clock := st.clock - c) ds \
   \         (FST res with clock := (FST res).clock - c, SND res))";
val _ = emit "evaluate_decs_min_clock_typed" "evaluate_decs_min_clock";
val _ = replay "evaluate_decs_unclocked_to_clocked_lemma_typed"
  "(∀ck env (st:'ffi semanticPrimitives$state) d res. \
   \   evaluate_dec ck env st d res ⇒ ¬ck \
   \ ⇒ ∃c c'. evaluate_dec T env (st with clock := c) d \
   \         (FST res with clock := c', SND res)) ∧ \
   \ (∀ck env (st:'ffi semanticPrimitives$state) ds res. \
   \   evaluate_decs ck env st ds res ⇒ ¬ck \
   \ ⇒ ∃c c'. evaluate_decs T env (st with clock := c) ds \
   \         (FST res with clock := c', SND res))";
val _ = emit "evaluate_decs_unclocked_to_clocked_typed"
  "evaluate_decs_unclocked_to_clocked";
val _ = replay "wf_dec_lem_typed"
  "WF $ ($< : num -> num -> bool) LEX measure dec_size";
val wf_dec_probe = prove(
  ``WF $ ($< : num -> num -> bool) LEX measure dec_size``, simp[WF_LEX]);
val dec_ind_probe = MATCH_MP WF_INDUCTION_THM wf_dec_probe;
val _ = show "dec_ind_typed" dec_ind_probe;
val _ = emit "evaluate_decs_total_lemma_typed" "evaluate_decs_total_lemma";
val _ = emit "big_clocked_dec_total_typed" "big_clocked_dec_total";
val _ = emit "big_clocked_decs_total_typed" "big_clocked_decs_total";
val _ = emit "big_dec_unclocked_no_timeout_typed" "big_dec_unclocked_no_timeout";
