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
val _ = replay "with_clock_clock_typed"
  "!(s :'ffi state) (a :num). (s with clock := a).clock = a";
val _ = replay "add_clock_typed"
  "(∀(ck :bool) (env :v sem_env) (s :'ffi state) (e :exp) \
   \ (r1 :'ffi state # (v, v) result). \
   \ evaluate ck env s e r1 ⇒ \
   \ ∀(s' :'ffi state) (r' :(v, v) result). \
   \ (r1 = (s',r')) ∧ (ck = F) ⇒ \
   \ ∃(c :num). evaluate T env (s with clock := c) e \
   \   (s' with clock := 0,r')) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (s :'ffi state) (es :exp list) \
   \ (r1 :'ffi state # (v list, v) result). \
   \ evaluate_list ck env s es r1 ⇒ \
   \ ∀(s' :'ffi state) (r' :(v list, v) result). \
   \ (r1 = (s',r')) ∧ (ck = F) ⇒ \
   \ ∃(c :num). evaluate_list T env (s with clock := c) es \
   \   (s' with clock := 0,r')) ∧ \
   \ ∀(ck :bool) (env :v sem_env) (s :'ffi state) (v :v) \
   \ (pes :(pat # exp) list) (err_v :v) \
   \ (r1 :'ffi state # (v, v) result). \
   \ evaluate_match ck env s v pes err_v r1 ⇒ \
   \ ∀(s' :'ffi state) (r' :(v, v) result). \
   \ (r1 = (s',r')) ∧ (ck = F) ⇒ \
   \ ∃(c :num). evaluate_match T env (s with clock := c) v pes err_v \
   \   (s' with clock := 0,r')";
val _ = replay "clock_monotone_typed"
  "(∀(ck :bool) (env :v sem_env) (s :'ffi state) (e :exp) \
   \ (r1 :'ffi state # (v, v) result). \
   \ evaluate ck env s e r1 ⇒ \
   \ ∀(s' :'ffi state) (r' :(v, v) result). \
   \ (r1 = (s',r')) ∧ (ck = T) ⇒ (s'.clock ≤ s.clock)) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (s :'ffi state) (es :exp list) \
   \ (r1 :'ffi state # (v list, v) result). \
   \ evaluate_list ck env s es r1 ⇒ \
   \ ∀(s' :'ffi state) (r' :(v list, v) result). \
   \ (r1 = (s',r')) ∧ (ck = T) ⇒ (s'.clock ≤ s.clock)) ∧ \
   \ ∀(ck :bool) (env :v sem_env) (s :'ffi state) (v :v) \
   \ (pes :(pat # exp) list) (err_v :v) \
   \ (r1 :'ffi state # (v, v) result). \
   \ evaluate_match ck env s v pes err_v r1 ⇒ \
   \ ∀(s' :'ffi state) (r' :(v, v) result). \
   \ (r1 = (s',r')) ∧ (ck = T) ⇒ (s'.clock ≤ s.clock)";
val _ = replay "with_same_clock_typed"
  "!(s :'ffi state). (s with clock := s.clock) = s";
val _ = emit "big_clocked_unclocked_equiv_typed"
  "big_clocked_unclocked_equiv";
val _ = emit "big_clocked_unclocked_equiv_list_typed"
  "big_clocked_unclocked_equiv_list";
(* Remaining bigClock declarations: local helpers replayed with inferred types,
   exported theorems emitted from bigClockTheory. *)
val _ = replay "wf_lem_typed"
  "WF ((($< :(num->num->bool)) LEX measure ast$exp_size))";
val wf_lem_probe = prove(
  ``WF ((($< :(num->num->bool)) LEX measure ast$exp_size))``,
  rw [] \\ match_mp_tac WF_LEX \\ rw [prim_recTheory.WF_LESS]);
val ind_probe = SIMP_RULE (srw_ss()) [wf_lem_probe]
  (Q.ISPEC `(($< :(num->num->bool)) LEX measure ast$exp_size)` WF_INDUCTION_THM);
val _ = show "ind_typed" ind_probe;
val _ = replay "eval_list_total_typed"
  "∀(s :'ffi state) (env :v sem_env) (l :ast$exp list) (i :(mlstring, mlstring) id option) (count' :num). \
   \ (∀(p_1 :num) (p_2 :ast$exp). \
   \    p_1 < count' ∨ p_1 = count' ∧ ast$exp_size p_2 < ast$exp_size (ast$Con i l) ⇒ \
   \    ∀(s' :'ffi state) (env' :v sem_env). \
   \    ∃(s1 :'ffi state) (r1 :(v, v) result). \
   \      evaluate T env' (s' with clock := p_1) p_2 (s1,r1)) \
   \ ⇒ ∃(s2 :'ffi state) (r2 :(v list, v) result). \
   \      evaluate_list T env (s with clock := count') l (s2,r2)";
val _ = replay "eval_list_total_app_typed"
  "∀(s :'ffi state) (env :v sem_env) (es :ast$exp list) (i :num) (count' :num) (op :ast$op). \
   \ (∀(p_1 :num) (p_2 :ast$exp). \
   \    p_1 < count' ∨ p_1 = count' ∧ ast$exp_size p_2 < ast$exp_size (ast$App op es) ⇒ \
   \    ∀(s' :'ffi state) (env' :v sem_env). \
   \    ∃(s1 :'ffi state) (r1 :(v, v) result). \
   \      evaluate T env' (s' with clock := p_1) p_2 (s1,r1)) \
   \ ⇒ ∃(s2 :'ffi state) (r2 :(v list, v) result). \
   \      evaluate_list T env (s with clock := count') es (s2,r2)";
val _ = replay "eval_match_total_typed"
  "∀(s :'ffi state) (env :v sem_env) (l :(ast$pat # ast$exp) list) \
   \ (i :num) (count' :num) (v :v) (err_v :v) (e' :ast$exp). \
   \ (∀(p_1 :num) (p_2 :ast$exp). \
   \    p_1 < count' ∨ p_1 = count' ∧ ast$exp_size p_2 < ast$exp_size (ast$Mat e' l) ⇒ \
   \    ∀(s' :'ffi state) (env' :v sem_env). \
   \    ∃(s1 :'ffi state) (r1 :(v, v) result). \
   \      evaluate T env' (s' with clock := p_1) p_2 (s1,r1)) ∧ \
   \ s.clock ≤ count' \
   \ ⇒ ∃(s2 :'ffi state) (r2 :(v, v) result). \
   \      evaluate_match T env s v l err_v (s2,r2)";
val _ = replay "eval_handle_total_typed"
  "∀(env :v sem_env) (s :'ffi state) (l :(ast$pat # ast$exp) list) \
   \ (i :num) (count' :num) (v :v) (err_v :v) (e' :ast$exp). \
   \ (∀(p_1 :num) (p_2 :ast$exp). \
   \    p_1 < count' ∨ p_1 = count' ∧ \
   \    ast$exp_size p_2 < ast$exp_size e' + \
   \      (list_size (pair_size ast$pat_size ast$exp_size) l + 1) ⇒ \
   \    ∀(s' :'ffi state) (env' :v sem_env). \
   \    ∃(s1 :'ffi state) (r1 :(v, v) result). \
   \      evaluate T env' (s' with clock := p_1) p_2 (s1,r1)) ∧ \
   \ s.clock ≤ count' \
   \ ⇒ ∃(s2 :'ffi state) (r2 :(v, v) result). \
   \      evaluate_match T env s v l err_v (s2,r2)";
val _ = replay "evaluate_raise_empty_ctor_typed"
  "∀(ck :bool) (s :'ffi state) (env :v sem_env) (x :v) \
   \ (cn :(mlstring, mlstring) id option). \
   \ ∃(err :v error_result). evaluate ck env s (ast$Raise (ast$Con cn [])) (s, Rerr err)";
val _ = replay "big_clocked_total_lem_typed"
  "∀(count_e :num # ast$exp) (env :v sem_env) (s :'ffi state). \
   \ ∃(s' :'ffi state) (r :(v, v) result). \
   \   evaluate T env (s with clock := FST count_e) (SND count_e) (s', r)";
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
  "(∀(ck :bool) (env :v sem_env) (st :'ffi state) (d :ast$dec) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_dec ck env st d res ⇒ ck ∧ \
   \   SND res ≠ Rerr (Rabort Rtimeout_error :v error_result) \
   \ ⇒ ∀(c :num). bigStep$evaluate_dec F env (st with clock := c) d \
   \       (FST res with clock := c, SND res)) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (st :'ffi state) (ds :ast$dec list) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_decs ck env st ds res ⇒ ck ∧ \
   \   SND res ≠ Rerr (Rabort Rtimeout_error :v error_result) \
   \ ⇒ ∀(c :num). bigStep$evaluate_decs F env (st with clock := c) ds \
   \       (FST res with clock := c, SND res))";
val _ = emit "evaluate_decs_clocked_to_unclocked_typed"
  "evaluate_decs_clocked_to_unclocked";
val _ = replay "evaluate_decs_add_to_clock_lemma_typed"
  "(∀(ck :bool) (env :v sem_env) (st :'ffi state) (d :ast$dec) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_dec ck env st d res ⇒ ck ∧ \
   \   SND res ≠ Rerr (Rabort Rtimeout_error :v error_result) \
   \ ⇒ ∀(extra :num). bigStep$evaluate_dec T env (st with clock := st.clock + extra) d \
   \       (FST res with clock := (FST res).clock + extra, SND res)) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (st :'ffi state) (ds :ast$dec list) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_decs ck env st ds res ⇒ ck ∧ \
   \   SND res ≠ Rerr (Rabort Rtimeout_error :v error_result) \
   \ ⇒ ∀(extra :num). bigStep$evaluate_decs T env (st with clock := st.clock + extra) ds \
   \       (FST res with clock := (FST res).clock + extra, SND res))";
val _ = emit "evaluate_decs_add_to_clock_typed" "evaluate_decs_add_to_clock";
val _ = replay "evaluate_decs_clock_mono_lemma_typed"
  "(∀(ck :bool) (env :v sem_env) (st :'ffi state) (d :ast$dec) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_dec ck env st d res ⇒ ck ⇒ (FST res).clock ≤ st.clock) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (st :'ffi state) (ds :ast$dec list) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_decs ck env st ds res ⇒ ck ⇒ (FST res).clock ≤ st.clock)";
val _ = emit "evaluate_decs_clock_mono_typed" "evaluate_decs_clock_mono";
val _ = replay "evaluate_decs_min_clock_lemma_typed"
  "(∀(ck :bool) (env :v sem_env) (st :'ffi state) (d :ast$dec) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_dec ck env st d res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error :v error_result) ⇒ \
   \   ∀(c :num). c ≤ st.clock ∧ c ≤ (FST res).clock ⇒ \
   \   bigStep$evaluate_dec T env (st with clock := st.clock - c) d \
   \       (FST res with clock := (FST res).clock - c, SND res)) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (st :'ffi state) (ds :ast$dec list) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_decs ck env st ds res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error :v error_result) ⇒ \
   \   ∀(c :num). c ≤ st.clock ∧ c ≤ (FST res).clock ⇒ \
   \   bigStep$evaluate_decs T env (st with clock := st.clock - c) ds \
   \       (FST res with clock := (FST res).clock - c, SND res))";
val _ = emit "evaluate_decs_min_clock_typed" "evaluate_decs_min_clock";
val _ = replay "evaluate_decs_unclocked_to_clocked_lemma_typed"
  "(∀(ck :bool) (env :v sem_env) (st :'ffi state) (d :ast$dec) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_dec ck env st d res ⇒ ¬ck \
   \ ⇒ ∃(c c' :num). bigStep$evaluate_dec T env (st with clock := c) d \
   \       (FST res with clock := c', SND res)) ∧ \
   \ (∀(ck :bool) (env :v sem_env) (st :'ffi state) (ds :ast$dec list) \
   \ (res :'ffi state # (v sem_env, v) result). \
   \   bigStep$evaluate_decs ck env st ds res ⇒ ¬ck \
   \ ⇒ ∃(c c' :num). bigStep$evaluate_decs T env (st with clock := c) ds \
   \       (FST res with clock := c', SND res))";
val _ = emit "evaluate_decs_unclocked_to_clocked_typed"
  "evaluate_decs_unclocked_to_clocked";
val _ = replay "wf_dec_lem_typed"
  "WF (($< : num -> num -> bool) LEX measure ast$dec_size)";
val wf_dec_probe = prove(
  ``WF (($< : num -> num -> bool) LEX measure ast$dec_size)``, simp[WF_LEX]);
val dec_ind_probe = MATCH_MP WF_INDUCTION_THM wf_dec_probe;
val _ = show "dec_ind_typed" dec_ind_probe;
val _ = emit "evaluate_decs_total_lemma_typed" "evaluate_decs_total_lemma";
val _ = emit "big_clocked_dec_total_typed" "big_clocked_dec_total";
val _ = emit "big_clocked_decs_total_typed" "big_clocked_decs_total";
val _ = emit "big_dec_unclocked_no_timeout_typed" "big_dec_unclocked_no_timeout";
