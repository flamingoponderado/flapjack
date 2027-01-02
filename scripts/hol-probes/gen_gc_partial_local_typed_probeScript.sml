(* Typed captures for the gen_gc_partial reviewed rows that earlier probes did not
   cover (task 180). The theory is built in a private copy of the pinned CakeML
   tree (commit 857f0d98d); see scripts/hol-probes/README.md for the build
   recipe and the CAKEML load path. Exported theorems and definitions are
   fetched from the theory DB; `[local]` theorems are parsed from the pinned
   source text with SML antiquotation splices expanded; derived theorems and
   `val ... = Q.prove(...)` lemmas are captured through the statement named in
   each comment. *)
load "preamble";
load "gen_gc_partialTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open gen_gc_partialTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val _ = ParseExtras.temp_loose_equality();


fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "
")
  end;

fun emit_exported label name =
  case DB.lookup {Thy="gen_gc_partial",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => (case OS.Process.getEnv "FLAPJACK_HOL_PROBE_DIR" of
      SOME p => OS.Path.concat (OS.Path.dir (OS.Path.dir p), "cakeml")
    | NONE => raise Fail "CAKEML or FLAPJACK_HOL_PROBE_DIR is required");

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_cake, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_text = source_text_of "compiler/backend/gc/gen_gc_partialScript.sml";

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

(* SML antiquotation `^x` splices the term bound by `val x = ...` in the source
   script. Deleting the marker loses the type constraint the spliced term
   carries and unlinks type variables that the splice shares between conjuncts
   (e.g. source_to_flatProof's `val s_i1 = ``s_i1 : ('f_orac_st, 'ffi)
   flatSem$state``;` is spliced into both conjuncts of pmatch). Expand each
   splice to the bound term instead; a splice whose binding is not recognised
   is left intact, so the re-parse fails loudly rather than silently weakening
   the captured statement. *)
local
  fun lead_trim s =
    Substring.string (Substring.dropl
      (fn c => c = #" " orelse c = #"\t") (Substring.full s));

  fun tail_trim s =
    let
      fun drop [] = []
        | drop (c :: rest) =
            if c = #" " orelse c = #"\t" orelse c = #";" then drop rest
            else c :: rest
    in String.implode (List.rev (drop (List.rev (String.explode s)))) end;

  (* ``term`` or curly-quoted “term” (UTF-8), possibly spanning lines *)
  fun quoted body =
    let
      fun close acc [] = NONE
        | close acc (#"`" :: #"`" :: _) = SOME (String.implode (List.rev acc))
        | close acc (#"\226" :: #"\128" :: #"\157" :: _) =
            SOME (String.implode (List.rev acc))
        | close acc (c :: rest) = close (c :: acc) rest
      fun scan [] = NONE
        | scan (#"`" :: #"`" :: rest) = close [] rest
        | scan (#"\226" :: #"\128" :: #"\156" :: rest) = close [] rest
        | scan (_ :: rest) = scan rest
    in scan (String.explode body) end;

  fun ends_semi s =
    let
      fun go [] = false
        | go (c :: rest) =
            if c = #" " orelse c = #"\t" then go rest else c = #";"
    in go (List.rev (String.explode s)) end;

  (* the `val name = ...` chunk, joined across lines until the term closes *)
  fun chunk_for lines name =
    let
      val pre = "val " ^ name ^ " ="
      fun scan [] = NONE
        | scan (l :: rest) =
            if String.isPrefix pre (lead_trim l) then
              let
                fun take acc [] = SOME (String.concatWith "\n" (List.rev acc))
                  | take acc (m :: ms) =
                      let val acc' = m :: acc in
                        if isSome (quoted (String.concatWith "\n" (List.rev acc')))
                           orelse ends_semi m
                        then SOME (String.concatWith "\n" (List.rev acc'))
                        else take acc' ms
                      end
              in
                case take [l] rest of
                  NONE => NONE
                | SOME c =>
                    SOME (String.extract (lead_trim c, String.size pre, NONE))
              end
            else scan rest
    in scan lines end;

  (* `rand ``l = r`` ` splices the right-hand side of the equation *)
  fun after_last_eq q =
    let
      fun go acc [] = String.implode (List.rev acc)
        | go acc (#" " :: #"=" :: #" " :: rest) = go [] rest
        | go acc (c :: rest) = go (c :: acc) rest
    in lead_trim (go [] (String.explode q)) end;

  (* the type written in `x : ty`, or in `mk_var ("x", ``: ty``)` *)
  fun type_text body =
    case quoted body of
      NONE => NONE
    | SOME q =>
        let val q' = lead_trim q in
          if String.isPrefix ":" q' then
            SOME (tail_trim (String.extract (q', 1, NONE)))
          else
            (case Substring.position ":" (Substring.full q) of
               (_, rhs) =>
                 if Substring.isEmpty rhs then NONE
                 else SOME (tail_trim
                   (String.extract (Substring.string rhs, 1, NONE))))
        end;

  fun expansion lines name =
    case chunk_for lines name of
      NONE => NONE
    | SOME body =>
        if String.isPrefix "mk_var" (lead_trim body) then
          let
            fun from_type_of () =
              case Substring.position "type_of " (Substring.full body) of
                (_, rhs) =>
                  if Substring.isEmpty rhs then NONE
                  else
                    let
                      val rest = Substring.string
                        (Substring.triml (String.size "type_of ") rhs)
                      val ys = String.tokens
                        (fn c => not (Char.isAlphaNum c) andalso c <> #"_") rest
                    in
                      case ys of
                        [] => NONE
                      | (y :: _) =>
                          (case chunk_for lines y of
                             NONE => NONE
                           | SOME yb => type_text yb)
                    end
          in
            case type_text body of
              SOME ty => SOME ("(" ^ name ^ " : " ^ ty ^ ")")
            | NONE =>
                (case from_type_of () of
                   SOME ty => SOME ("(" ^ name ^ " : " ^ ty ^ ")")
                 | NONE => NONE)
          end
        else if String.isPrefix "rand" (lead_trim body) then
          (case quoted body of
             SOME q => SOME ("(" ^ after_last_eq q ^ ")")
           | NONE => NONE)
        else
          (case quoted body of
             SOME q => SOME ("(" ^ q ^ ")")
           | NONE => NONE);
in
  fun strip_antiquote s =
    let
      val lines = String.fields (fn c => c = #"\n") source_text
      fun take_name (cs, acc) =
        case cs of
          (c :: rest) =>
            if Char.isAlphaNum c orelse c = #"_"
            then take_name (rest, c :: acc)
            else (String.implode (List.rev acc), cs)
        | [] => (String.implode (List.rev acc), [])
      fun go [] acc = String.concat (List.rev acc)
        | go (#"^" :: rest) acc =
            let val (name, rest') = take_name (rest, []) in
              case expansion lines name of
                SOME e => go rest' (e :: acc)
              | NONE => go rest (String.str #"^" :: acc)
            end
        | go (c :: rest) acc = go rest (String.str c :: acc)
    in go (String.explode s) [] end;
end;


fun capture label name =
  let val tm = Parse.Term [QUOTE (strip_antiquote (statement_of name))]
  in (print (label ^ "="); print_term tm; print "\n") end;

(* `val name = Q.prove(`stmt`, ...)` : capture the quoted statement itself. *)
fun qprove_term_of name =
  let
    val whole = String.concatWith "\n" source_lines
    fun find prefix i = if i + String.size prefix > String.size whole then raise Fail ("no qprove " ^ name)
      else if String.substring (whole,i,String.size prefix) = prefix then i
      else find prefix (i+1)
    val prefix = "val " ^ name ^ " ="
    val k = find prefix 0
    val rest = String.extract (whole, k + String.size prefix, NONE)
    fun first_tick i = if i >= String.size rest then raise Fail ("no quote " ^ name)
      else if String.sub (rest,i) = #"`" then i else first_tick (i+1)
    val i = first_tick 0
    fun end_tick j = if j >= String.size rest then raise Fail ("no closing quote " ^ name)
      else if String.sub (rest,j) = #"`" then j else end_tick (j+1)
    val j = end_tick (i+1)
  in
    String.substring (rest, i+1, j-(i+1))
  end;

fun capture_qprove label name =
  let val tm = Parse.Term [QUOTE (strip_antiquote (qprove_term_of name))]
  in (print (label ^ "="); print_term tm; print "\n") end;

(* `Theorem name = Q.prove(`stmt`, ...)` : same quoted statement. *)
fun theorem_qprove_term_of name =
  let
    val whole = String.concatWith "\n" source_lines
    fun find prefix i = if i + String.size prefix > String.size whole then raise Fail ("no theorem qprove " ^ name)
      else if String.substring (whole,i,String.size prefix) = prefix then i
      else find prefix (i+1)
    val prefix = "Theorem " ^ name
    val k = find prefix 0
    val rest = String.extract (whole, k + String.size prefix, NONE)
    fun first_tick i = if i >= String.size rest then raise Fail ("no quote " ^ name)
      else if String.sub (rest,i) = #"`" then i else first_tick (i+1)
    val i = first_tick 0
    fun end_tick j = if j >= String.size rest then raise Fail ("no closing quote " ^ name)
      else if String.sub (rest,j) = #"`" then j else end_tick (j+1)
    val j = end_tick (i+1)
  in
    String.substring (rest, i+1, j-(i+1))
  end;

fun capture_theorem_qprove label name =
  let val tm = Parse.Term [QUOTE (strip_antiquote (theorem_qprove_term_of name))]
  in (print (label ^ "="); print_term tm; print "\n") end;

(* `val name = ... ``stmt`` ...` : capture the first antiquotation quote after
   the binding, e.g. a blastLib.BBLAST_PROVE statement. *)
fun val_quote_term_of name =
  let
    val whole = String.concatWith "
" source_lines
    fun find prefix i = if i + String.size prefix > String.size whole then raise Fail ("no val " ^ name)
      else if String.substring (whole,i,String.size prefix) = prefix then i
      else find prefix (i+1)
    val prefix = "val " ^ name ^ " ="
    val k = find prefix 0
    val rest = String.extract (whole, k + String.size prefix, NONE)
    fun findOpen i = if i + 2 > String.size rest then raise Fail ("no quote " ^ name)
      else if String.substring (rest,i,2) = "``" then i else findOpen (i+1)
    val i = findOpen 0
    fun findClose j = if j + 2 > String.size rest then raise Fail ("no closing quote " ^ name)
      else if String.substring (rest,j,2) = "``" then j else findClose (j+1)
    val j = findClose (i+2)
  in
    String.substring (rest, i+2, j-(i+2))
  end;

fun capture_val_quote label name =
  let val tm = Parse.Term [QUOTE (strip_antiquote (val_quote_term_of name))]
  in (print (label ^ "="); print_term tm; print "
") end;


(*
 * gen_gc_partialScript.sml declares several names more than once. Capture
 * the duplicate declarations at their exact source lines: gc_move_data_r1 at
 * 796, 884 and 1137; gc_move_ref_list_heap_length at 643; and
 * el_length_to_gen_heap_element at 902.
 *)
fun statement_at lineno =
  let
    val body = List.drop (source_lines, lineno)
    fun take [] = []
      | take (l :: rest) =
          if String.isPrefix "Proof" (strip_leading l) then []
          else l :: take rest
  in String.concatWith "\n" (take body) end;

fun capture_at label lineno =
  let val tm = Parse.Term [QUOTE (strip_antiquote (statement_at lineno))]
  in (print (label ^ "="); print_term tm; print "\n") end;

val _ = capture_at "gc_move_data_r1_typed" 1137;
val _ = capture_at "gc_move_data_r1_796_typed" 796;
val _ = capture_at "gc_move_data_r1_884_typed" 884;
val _ = capture_at "gc_move_ref_list_heap_length_643_typed" 643;
val _ = capture_at "el_length_to_gen_heap_element_902_typed" 902;

val _ = capture "gc_move_ref_list_IMP_typed" "gc_move_ref_list_IMP";
val _ = capture "partial_gc_IMP_typed" "partial_gc_IMP";
val _ = emit_exported "partial_gc_IMP_exported_typed" "partial_gc_IMP";
val _ = capture "to_gen_heap_list_heap_length_typed" "to_gen_heap_list_heap_length";
val _ = capture "has_old_ptr_APPEND_typed" "has_old_ptr_APPEND";
val _ = capture "heap_segment_length_typed" "heap_segment_length";
val _ = capture "gc_move_list_APPEND_typed" "gc_move_list_APPEND";
val _ = capture "gc_move_list_r1_typed" "gc_move_list_r1";
val _ = capture "to_gen_heap_address_11_typed" "to_gen_heap_address_11";
val _ = capture "MAP_to_gen_heap_address_11_typed" "MAP_to_gen_heap_address_11";
val _ = capture "gc_forward_ptr_data_pres_typed" "gc_forward_ptr_data_pres";
val _ = capture "gc_move_with_refs_typed" "gc_move_with_refs";
val _ = capture "gc_move_list_with_refs_typed" "gc_move_list_with_refs";
val _ = capture "gc_move_data_with_refs_typed" "gc_move_data_with_refs";
val _ = capture "APPEND_LENGTH_IMP_typed" "APPEND_LENGTH_IMP";
val _ = capture "roots_ok_APPEND_typed" "roots_ok_APPEND";
val _ = capture "roots_ok_CONS_typed" "roots_ok_CONS";
val _ = capture "MEM_to_gen_heap_IMP_MEM_typed" "MEM_to_gen_heap_IMP_MEM";
val _ = capture "new_f_FDOM_typed" "new_f_FDOM";
val _ = capture "new_f_FAPPLY_typed" "new_f_FAPPLY";
val _ = capture "heap_lookup_old_IMP_ALT_typed" "heap_lookup_old_IMP_ALT";
val _ = capture "heap_lookup_refs_IMP_ALT_typed" "heap_lookup_refs_IMP_ALT";
val _ = capture "ADDR_MAP_ID_typed" "ADDR_MAP_ID";
val _ = capture "MEM_heap_old_typed" "MEM_heap_old";
val _ = capture "FILTER_isForward_to_gen_typed" "FILTER_isForward_to_gen";
val _ = capture "isSomeData_to_gen_heap_IMP_typed" "isSomeData_to_gen_heap_IMP";
val _ = capture "refs_to_roots_APPEND_typed" "refs_to_roots_APPEND";
val _ = capture "to_gen_heap_element_isSomeData_typed" "to_gen_heap_element_isSomeData";
val _ = capture "heap_lookup_GT_FALSE_typed" "heap_lookup_GT_FALSE";
val _ = capture "heap_lookup_to_gen_heap_element_typed" "heap_lookup_to_gen_heap_element";
val _ = capture "gc_move_ref_list_isSomeDataElement_typed" "gc_move_ref_list_isSomeDataElement";
val _ = capture "ptr_Real_lemma_typed" "ptr_Real_lemma";
val _ = capture "partial_gc_refs_isSomeDataElement_isSomeDataElement_typed"
  "partial_gc_refs_isSomeDataElement_isSomeDataElement";
val _ = capture "isSomeData_to_gen_heap_IMP_isSomeData_typed"
  "isSomeData_to_gen_heap_IMP_isSomeData";
val _ = capture "refs_root_IMP_isSomeData_typed" "refs_root_IMP_isSomeData";
val _ = capture "ADDR_MAP_APPEND_LENGTH_IMP_typed" "ADDR_MAP_APPEND_LENGTH_IMP";
val _ = capture "heap_lookup_by_f_isSomeData_lemma_typed" "heap_lookup_by_f_isSomeData_lemma";
val _ = capture "LENGTH_ADDR_MAP_typed" "LENGTH_ADDR_MAP";
val _ = capture "heap_lookup_similar_data_IMP_typed" "heap_lookup_similar_data_IMP";
val _ = capture "new_f_old_parts_typed" "new_f_old_parts";
val _ = capture "IMP_gen_inv_typed" "IMP_gen_inv";
val _ = capture "simple_rel_refl_typed" "simple_rel_refl";
val _ = capture "simple_rel_trans_typed" "simple_rel_trans";
val _ = capture "gc_forward_ptr_lookup_DataElement_typed" "gc_forward_ptr_lookup_DataElement";
val _ = capture "gc_forward_ptr_APPEND_typed" "gc_forward_ptr_APPEND";
val _ = capture "gc_forward_ptr_APPEND_APPEND_typed" "gc_forward_ptr_APPEND_APPEND";
val _ = capture "heap_segment_gc_forward_ptr_typed" "heap_segment_gc_forward_ptr";
