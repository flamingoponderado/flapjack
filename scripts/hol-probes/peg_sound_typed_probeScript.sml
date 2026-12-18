(* Typed source declarations for pegSoundScript (task 273): the `mkNd` tree
   laws that pegSound's soundness proof builds on. *)
load "pegSoundTheory";
open HolKernel Parse boolLib bossLib;
open pegSoundTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "valid_ptree_mkNd_typed" "pegSound" "valid_ptree_mkNd";
val _ = emitIn "ptree_head_mkNd_typed" "pegSound" "ptree_head_mkNd";
val _ = emitIn "ptree_list_loc_SING_typed" "pegSound" "ptree_list_loc_SING";
val _ = emitIn "ptree_fringemkNd_typed" "pegSound" "ptree_fringemkNd";
val _ = emitIn "valid_locs_mkNd_typed" "pegSound" "valid_locs_mkNd";
val _ = emitIn "valid_lptree_mkNd_typed" "pegSound" "valid_lptree_mkNd";
val _ = emitIn "real_fringe_mkNd_typed" "pegSound" "real_fringe_mkNd";
val _ = emitIn "mkNd_11_typed" "pegSound" "mkNd_11";
val _ = emitIn "Success_COND_Failure_typed" "pegSound" "Success_COND_Failure";
val _ = emitIn "peg_TF_typed" "pegSound" "peg_TF";
val _ = emitIn "peg_FT_typed" "pegSound" "peg_FT";
val _ = emitIn "peg_eval_rpt_never_NONE_typed" "pegSound" "peg_eval_rpt_never_NONE";
val _ = emitIn "peg_eval_seql_NIL_typed" "pegSound" "peg_eval_seql_NIL";
val _ = emitIn "MAP_TK_11_typed" "pegSound" "MAP_TK_11";
val _ = emitIn "peg_eval_choicel_SING_typed" "pegSound" "peg_eval_choicel_SING";
val _ = emitIn "peg_eval_tokSymP_typed" "pegSound" "peg_eval_tokSymP";
val _ = emitIn "pegsym_to_sym_def_typed" "pegSound" "pegsym_to_sym_def";
val _ = emitIn "length_no_greater_typed" "pegSound" "length_no_greater";
val _ = emitIn "peg_eval_try_typed" "pegSound" "peg_eval_try";
val _ = emitIn "not_peg0_LENGTH_decreases_typed" "pegSound" "not_peg0_LENGTH_decreases";
val _ = emitIn "peg_eval_TypeDec_wrongtok_typed" "pegSound" "peg_eval_TypeDec_wrongtok";
val _ = emitIn "peg_eval_TypeAbbrevDec_wrongtok_typed" "pegSound" "peg_eval_TypeAbbrevDec_wrongtok";
val _ = emitIn "peg_eval_Structure_wrongtok_typed" "pegSound" "peg_eval_Structure_wrongtok";
val _ = emitIn "peg_eval_LetDec_wrongtok_typed" "pegSound" "peg_eval_LetDec_wrongtok";
val _ = emitIn "peg_eval_nUQConstructor_wrongtok_typed" "pegSound" "peg_eval_nUQConstructor_wrongtok";
val _ = emitIn "peg_eval_nConstructor_wrongtok_typed" "pegSound" "peg_eval_nConstructor_wrongtok";
val _ = emitIn "peg_eval_nV_wrongtok_typed" "pegSound" "peg_eval_nV_wrongtok";
val _ = emitIn "peg_eval_nFQV_wrongtok_typed" "pegSound" "peg_eval_nFQV_wrongtok";
val _ = emitIn "peg_eval_nTyOp_wrongtok_typed" "pegSound" "peg_eval_nTyOp_wrongtok";
val _ = emitIn "peg_eval_seql_CONS_typed" "pegSound" "peg_eval_seql_CONS";
val _ = emitIn "ptree_head_NT_mkNd_typed" "pegSound" "ptree_head_NT_mkNd";
val _ = emitIn "rfringe_length_not_nullable_typed" "pegSound" "rfringe_length_not_nullable";
val _ = emitIn "peg_EbaseParen_sound_typed" "pegSound" "peg_EbaseParen_sound";
val _ = emitIn "ptPapply_lemma_typed" "pegSound" "ptPapply_lemma";
val _ = emitIn "peg_linfix_correct_lemma_typed" "pegSound" "peg_linfix_correct_lemma";

(* Typed captures for gramProps/cmlPEG generated facts used by peg_sound. *)
val _ = emitIn "NT_rank_def_typed" "gramProps" "NT_rank_def";

(* Typed captures for gramProps declarations used by the parser chain. *)
val _ = emitIn "cmlG_FDOM_typed" "gramProps" "cmlG_FDOM";
val _ = emitIn "fringe_lengths_def_typed" "gramProps" "fringe_lengths_def";
val _ = emitIn "derives_singleTOK_typed" "gramProps" "derives_singleTOK";

(* The soundness theorem itself, for its @[hol] tag. *)
val _ = emitIn "peg_sound_typed" "pegSound" "peg_sound";
