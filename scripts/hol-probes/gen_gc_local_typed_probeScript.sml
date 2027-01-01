(* Typed captures for gen_gcScript declarations captured from the pinned
   source text (local theorems) or the theory DB (exported theorems). *)
load "preamble";
load "gen_gcTheory";
open HolKernel Parse boolLib bossLib;
open preamble gen_gcTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "gen_gc", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in gen_gc>\n");

val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => raise Fail "CAKEML is required";

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_cake, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_text = source_text_of "compiler/backend/gc/gen_gcScript.sml";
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
          if String.isPrefix stop (strip_leading l) then []
          else l :: take rest
    val stmt = String.concatWith "\n" (take body)
  in
    if String.size stmt = 0 then raise Fail ("empty statement " ^ name)
    else stmt
  end;

fun capture label name =
  let val tm = Parse.Term [QUOTE (statement_of name)]
  in (print (label ^ "="); print_term tm; print "\n") end;

fun statement_at lineno =
  let
    val body = List.drop (source_lines, lineno)
    fun take [] = []
      | take (l :: rest) =
          if String.isPrefix "Proof" (strip_leading l) then []
          else l :: take rest
  in String.concatWith "\n" (take body) end;

fun capture_at label lineno =
  let val tm = Parse.Term [QUOTE (statement_at lineno)]
  in (print (label ^ "="); print_term tm; print "\n") end;

val _ = capture_at "heaps_similar_lemma_356_typed" 356;
val _ = capture "gc_move_IMP_typed" "gc_move_IMP";
val _ = capture "heap_map_ForwardPointer_lemma_typed" "heap_map_ForwardPointer_lemma";
val _ = capture "isSomeDataOrForward_lemma_typed" "isSomeDataOrForward_lemma";
val _ = capture "NOT_IN_heap_addresses_typed" "NOT_IN_heap_addresses";
val _ = capture "NOT_IN_heap_addresses_gt_typed" "NOT_IN_heap_addresses_gt";
val _ = capture "IMP_if_equal_typed" "IMP_if_equal";
val _ = capture "heap_length_heap_expand_typed" "heap_length_heap_expand";
val _ = capture "ADDR_MAP_EQ_typed" "ADDR_MAP_EQ";
val _ = capture "gc_move_list_APPEND_lemma_typed" "gc_move_list_APPEND_lemma";
val _ = capture "heap_addresses_APPEND_typed" "heap_addresses_APPEND";
val _ = capture "heap_addresses_APPEND_IN_typed" "heap_addresses_APPEND_IN";
val _ = capture "GREATER_IMP_heap_lookup_typed" "GREATER_IMP_heap_lookup";
val _ = capture "heap_lookup_IMP_heap_addresses_GEN_typed"
  "heap_lookup_IMP_heap_addresses_GEN";
val _ = capture "pointers_ok_typed" "pointers_ok";
val _ = capture "gc_move_list_heap_length_typed" "gc_move_list_heap_length";
val _ = capture "gc_move_data_heap_length_typed" "gc_move_data_heap_length";
val _ = capture "gc_move_refs_heap_length_typed" "gc_move_refs_heap_length";
val _ = capture "gc_move_loop_gc_inv_typed" "gc_move_loop_gc_inv";
val _ = capture "reachable_addresses_gc_inv_r4_typed" "reachable_addresses_gc_inv_r4";
val _ = capture "heap_lookup_AND_APPEND_IMP_typed" "heap_lookup_AND_APPEND_IMP";
val _ = capture "heap_lookup_AND_PREPEND_IMP_typed" "heap_lookup_AND_PREPEND_IMP";
val _ = capture "FILTER_isForward_heap_expand_lemma_typed"
  "FILTER_isForward_heap_expand_lemma";
val _ = capture "heap_lookup_CONS_IMP_typed" "heap_lookup_CONS_IMP";
val _ = capture "heap_lookup_PREPEND_EXTEND_typed" "heap_lookup_PREPEND_EXTEND";
val _ = capture "IN_heap_addresses_LESS_typed" "IN_heap_addresses_LESS";
val _ = capture "gc_move_list_thm_typed" "gc_move_list_thm";
val _ = emit "gc_move_thm_typed" "gc_move_thm";
val _ = emit "gc_move_data_thm_typed" "gc_move_data_thm";
val _ = emit "gc_move_refs_lemma_typed" "gc_move_refs_lemma";
val _ = emit "gc_move_refs_thm_typed" "gc_move_refs_thm";
val _ = emit "gc_move_loop_thm_typed" "gc_move_loop_thm";
val _ = emit "gen_gc_thm_typed" "gen_gc_thm";
val _ = emit "gen_gc_ok_typed" "gen_gc_ok";
val _ = emit "gen_gc_a_typed" "gen_gc_a";
val _ = emit "gen_gc_related_typed" "gen_gc_related";
