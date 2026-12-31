(* Typed replay of three pan_commonProps statements whose theory is unbuilt in
   the probe tree. MAX_SET, MAX_LIST and fmap_to_alist come from the standard
   HOL theories opened by preamble. *)
load "preamble";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_pan_common_max_alist_probe";

Theorem max_set_MAX_LIST_replay:
  !xs. MAX_SET (set xs) = MAX_LIST xs
Proof
  Induct >> rw [] >> fs [MAX_LIST_def] >>
  ‘FINITE (set xs)’ by fs [] >>
  drule (MAX_SET_THM |> CONJUNCT2) >>
  disch_then (qspec_then ‘h’ assume_tac) >>
  fs [] >>
  TOP_CASE_TAC >> fs [MAX_DEF]
QED

Theorem max_set_count_length_replay:
  !n. MAX_SET (count n) = n - 1
Proof
  Induct >> rw [] >>
  fs [COUNT_SUC] >>
  ‘MAX_SET (n INSERT count n) =
   MAX n (MAX_SET (count n))’ by (
    ‘FINITE (count n)’ by fs [] >>
    metis_tac [MAX_SET_THM]) >>
  fs [MAX_DEF]
QED

Theorem fmap_to_alist_eq_fm_replay:
  ∀fm.
    FEMPTY |++ MAP (λ(x,y). (x,y)) (fmap_to_alist fm) = fm
Proof
  rw [] >>
  gs [MAP_values_fmap_to_alist] >>
  gs [FUPDATE_LIST_EQ_APPEND_REVERSE] >>
  ‘alist_to_fmap (REVERSE (fmap_to_alist fm)) =
   alist_to_fmap (fmap_to_alist fm)’ by (
    match_mp_tac ALL_DISTINCT_alist_to_fmap_REVERSE >>
    fs [ALL_DISTINCT_fmap_to_alist_keys]) >>
  gs []
QED

fun emit label th = (print (label ^ "="); print_term (concl th); print "\n");

val _ = emit "max_set_MAX_LIST_typed" max_set_MAX_LIST_replay;
val _ = emit "max_set_count_length_typed" max_set_count_length_replay;
val _ = emit "fmap_to_alist_eq_fm_typed" fmap_to_alist_eq_fm_replay;
