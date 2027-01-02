(* Typed source statements for bvl_inlineProof's local `val ... = prove(...)`
   helpers.  Each quoted statement is parsed from the pinned source text with
   the syntax/prelude overloads loaded. *)
load "preamble";
load "bvl_inlineProofTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => raise Fail "CAKEML is required";

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_cake, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_lines =
  String.fields (fn c => c = #"\n")
    (source_text_of "compiler/backend/proofs/bvl_inlineProofScript.sml");

fun val_quote_term_of_nth name remaining =
  let
    val whole = String.concatWith "\n" source_lines
    fun find prefix i remaining =
      if i + String.size prefix > String.size whole then
        raise Fail ("no val " ^ name)
      else if String.substring (whole, i, String.size prefix) = prefix then
        if remaining = 0 then i else find prefix (i + 1) (remaining - 1)
      else find prefix (i + 1) remaining
    val prefix = "val " ^ name ^ " ="
    val k = find prefix 0 remaining
    val rest = String.extract (whole, k + String.size prefix, NONE)
    fun findOpen i =
      if i + 2 > String.size rest then raise Fail ("no quote " ^ name)
      else if String.substring (rest, i, 2) = "``" then i
      else findOpen (i + 1)
    val i = findOpen 0
    fun findClose j =
      if j + 2 > String.size rest then raise Fail ("no closing quote " ^ name)
      else if String.substring (rest, j, 2) = "``" then j
      else findClose (j + 1)
    val j = findClose (i + 2)
  in
    String.substring (rest, i + 2, j - (i + 2))
  end;

fun val_quote_term_of name = val_quote_term_of_nth name 0;

fun capture label name =
  let val tm = Parse.Term [QUOTE (val_quote_term_of name)]
  in
    (print (label ^ "="); print_term tm; print "\n")
  end;

fun capture_val_quote_nth label name remaining =
  let val tm = Parse.Term [QUOTE (val_quote_term_of_nth name remaining)]
  in
    (print (label ^ "="); print_term tm; print "\n")
  end;

val _ = capture "FST_EQ_LEMMA_typed" "FST_EQ_LEMMA";
val _ = capture "remove_ticks_CONS_typed" "remove_ticks_CONS";
val _ = capture "tick_inline_all_acc_typed" "tick_inline_all_acc";
val _ = capture "tick_compile_prog_IMP_typed" "tick_compile_prog_IMP";
val _ = capture "subspt_union_lemma_typed" "subspt_union_lemma";
val _ = capture "tick_inline_all_domain_typed" "tick_inline_all_domain";
val _ = capture "exp_rel_swap_lemma_typed" "exp_rel_swap_lemma";
val _ = capture "exp_rel_rw_typed" "exp_rel_rw";
val _ = capture_val_quote_nth "exp_rel_rw_1077_typed" "exp_rel_rw" 1;
val _ = capture "lookup_tick_inline_all_typed" "lookup_tick_inline_all";
val _ = capture "subspt_tick_inline_typed" "subspt_tick_inline";
val _ = capture "semantics_tick_inline_typed" "semantics_tick_inline";
val _ = capture "let_op_sing_thm_typed" "let_op_sing_thm";
val _ = capture "semantics_let_op_typed" "semantics_let_op";
val _ = capture "remove_ticks_mk_tick_typed" "remove_ticks_mk_tick";
val _ = capture "is_small_aux_0_typed" "is_small_aux_0";
val _ = capture "is_small_aux_CONS_typed" "is_small_aux_CONS";
val _ = capture "is_small_aux_remove_ticks_typed" "is_small_aux_remove_ticks";
val _ = capture "is_rec_CONS_typed" "is_rec_CONS";
val _ = capture "is_rec_remove_ticks_typed" "is_rec_remove_ticks";
val _ = capture "must_inline_remove_ticks_typed" "must_inline_remove_ticks";
val _ = capture "map_fromAList_HASH_typed" "map_fromAList_HASH";
val _ = capture "inline_ticks_typed" "inline_ticks";
val _ = capture "comp_lemma_typed" "comp_lemma";
