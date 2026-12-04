(* Typed captures for the misc reviewed rows that earlier probes did not
   cover (task 184). The theory is built in a private copy of the pinned CakeML
   tree (commit 857f0d98d); see scripts/hol-probes/README.md for the build
   recipe and the CAKEML load path. Exported theorems and definitions are
   fetched from the theory DB; `[local]` theorems are parsed from the pinned
   source text with SML antiquotation splices expanded; derived theorems and
   `val ... = Q.prove(...)` lemmas are captured through the statement named in
   each comment. *)
load "preamble";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;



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
  case DB.lookup {Thy="misc",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

fun emit_from label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => raise Fail "CAKEML is required";

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_cake, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_text = source_text_of "misc/miscScript.sml";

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


fun type_rhs_text rest0 =
  let
    fun trimEnd str =
      let fun go [] = [] | go (c :: cs) = if c = #" " orelse c = #"	" then go cs else c :: cs
      in String.implode (List.rev (go (List.rev (String.explode str)))) end
    val s = trimEnd (Substring.string (Substring.dropl
      (fn c => c = #" " orelse c = #"	") (Substring.full rest0)))
    val n = String.size s
    fun byte i = Char.ord (String.sub (s, i))
    val curlyOpen = n >= 3 andalso byte 0 = 226 andalso byte 1 = 128 andalso byte 2 = 156
    val backOpen = n >= 2 andalso String.sub (s, 0) = #"`" andalso String.sub (s, 1) = #"`"
    val openLen = if curlyOpen then 3 else if backOpen then 2
      else raise Fail "no type quote"
    val curlyClose = n >= 3 andalso byte (n - 3) = 226 andalso byte (n - 2) = 128
      andalso byte (n - 1) = 157
    val backClose = n >= 2 andalso String.sub (s, n - 2) = #"`"
      andalso String.sub (s, n - 1) = #"`"
    val closeLen = if curlyClose then 3 else if backClose then 2
      else raise Fail "no closing type quote"
  in String.substring (s, openLen, n - openLen - closeLen) end;

fun multi_line_type_rhs s0 =
  let
    fun dropLeading str =
      let fun go [] = [] | go (c :: cs) = if c = #" " orelse c = #"	" orelse c = #"
" then go cs else c :: cs
      in String.implode (go (String.explode str)) end
    val s = dropLeading s0
    val n = String.size s
    fun byte i = Char.ord (String.sub (s, i))
    val curlyOpen = n >= 3 andalso byte 0 = 226 andalso byte 1 = 128 andalso byte 2 = 156
    val backOpen = n >= 2 andalso String.sub (s, 0) = #"`" andalso String.sub (s, 1) = #"`"
    val openLen = if curlyOpen then 3 else if backOpen then 2
      else raise Fail "no type quote"
    fun closing i =
      if i + openLen > n then raise Fail "no closing type quote"
      else if curlyOpen andalso byte i = 226 andalso byte (i+1) = 128 andalso byte (i+2) = 157 then i
      else if (not curlyOpen) andalso String.sub (s, i) = #"`" andalso String.sub (s, i+1) = #"`" then i
      else closing (i + 1)
    val j = closing openLen
  in String.substring (s, openLen, j - openLen) end;

fun type_label label thy name =
  let
    fun scan [] = raise Fail ("missing type abbreviation " ^ name)
      | scan (l :: ls) =
          let val t = strip_leading l in
            if not (String.isPrefix "Type " t) then scan ls
            else
              let
                val rest = String.extract (t, 5, NONE)
                val nm = Substring.string (Substring.takel
                  (fn c => Char.isAlphaNum c orelse c = #"_") (Substring.full (strip_leading rest)))
              in
                if nm <> name then scan ls
                else
                  let
                    val after0 = strip_leading (String.extract (rest, String.size nm, NONE))
                    val after = String.extract (after0, 1, NONE)
                    val joined = String.concatWith "
" (after :: ls)
                    val body = multi_line_type_rhs joined
                    val rhs = Parse.Type [QUOTE body]
                  in
                    print (label ^ "=Type " ^ name ^ " = " ^ type_to_string rhs ^ "\n")
                  end
              end
          end
  in scan source_lines end;

fun term_label label tm =
  (print (label ^ "="); print_term tm; print "
");

fun overload_term label name =
  let
    val prefix = "Overload " ^ name
    val line = List.find (fn l => String.isPrefix prefix (strip_leading l)) source_lines
    val line = case line of NONE => raise Fail ("missing overload " ^ name) | SOME l => l
    val afterName = String.extract (strip_leading line, String.size prefix, NONE)
    fun skipSpace str =
      let fun go [] = [] | go (c :: cs) = if c = #" " orelse c = #"	" then go cs else c :: cs
      in String.implode (go (String.explode str)) end
    val rest0 = skipSpace afterName
    val rest = skipSpace (String.extract (rest0, 1, NONE))
    (* The source delimits the term with curly double quotes (UTF-8 E2 80 9C /
       E2 80 9D) or ASCII double backticks; both end in byte 0x9C or 0x60. *)
    val n = String.size rest
    fun byte i = Char.ord (String.sub (rest, i))
    val curlyOpen = n >= 3 andalso byte 0 = 226 andalso byte 1 = 128 andalso byte 2 = 156
    val openLen = if curlyOpen then 3 else 2
    val body = Substring.string (Substring.slice (Substring.full rest, openLen, SOME (n - 2 * openLen)))
  in
    (Parse.clear_overloads_on name;
     print (label ^ "="); print_term (Parse.Term [QUOTE (strip_antiquote body)]); print "
")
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


(* LLOOKUP: Overload of a partially applied constructor *)
val _ = overload_term "LLOOKUP_typed" "LLOOKUP";
(* num_set: Type abbreviation *)
val _ = type_label "num_set_typed" "misc" "num_set";

(* FUNPOW_SUC_PLUS: FUNPOW of SUC is addition *)
val _ = emit_exported "FUNPOW_SUC_PLUS_typed" "FUNPOW_SUC_PLUS";
(* MOD_MINUS: complement modulo a multiple *)
val _ = emit_exported "MOD_MINUS_typed" "MOD_MINUS";
(* v2w_sing: a one-bit bool vector as a word *)
val _ = emit_exported "v2w_sing_typed" "v2w_sing";
(* FOLDR_FUNPOW: right fold of a constant function is FUNPOW *)
val _ = emit_exported "FOLDR_FUNPOW_typed" "FOLDR_FUNPOW";

(* copy_shape family *)
val _ = emit_exported "copy_shape_def_typed" "copy_shape_def";
val _ = emit_exported "eq_shape_IMP_domain_typed" "eq_shape_IMP_domain";
val _ = emit_exported "lookup_copy_shape_typed" "lookup_copy_shape";

(* size and bytearray facts *)
val _ = emit_exported "list_size_pair_size_MAP_FST_SND_typed" "list_size_pair_size_MAP_FST_SND";
val _ = emit_exported "mem_eq_imp_asm_write_bytearray_eq_typed" "mem_eq_imp_asm_write_bytearray_eq";
val _ = emit_exported "empty_sub_typed" "empty_sub";
val _ = emit_exported "ALL_DISTINCT_FLAT_typed" "ALL_DISTINCT_FLAT";
val _ = emit_exported "asm_write_bytearray_unchanged_all_words_typed" "asm_write_bytearray_unchanged_all_words";
val _ = emit_from "num_to_hex_string_def_typed" "ASCIInumbers" "num_to_hex_string_def";
val _ = emit_exported "num_to_hex_string_length_1_typed" "num_to_hex_string_length_1";
val _ = emit_exported "num_to_hex_string_length_2_typed" "num_to_hex_string_length_2";
(* fmap_update: HOL FUPDATE on a finite map *)
val _ = emit_exported "fmap_update_def_typed" "fmap_update_def";
(* shift helpers *)
val _ = emit_exported "shift_left_def_typed" "shift_left_def";
val _ = emit_exported "shift_right_def_typed" "shift_right_def";
val _ = emit_exported "arith_shift_right_def_typed" "arith_shift_right_def";
val _ = emit_exported "any_word64_ror_def_typed" "any_word64_ror_def";
val _ = emit_exported "shift_left_rwt_typed" "shift_left_rwt";
val _ = emit_exported "shift_right_rwt_typed" "shift_right_rwt";
val _ = emit_exported "arith_shift_right_rwt_typed" "arith_shift_right_rwt";
val _ = emit_exported "bytes_in_memory_change_domain_typed" "bytes_in_memory_change_domain";
val _ = emit_exported "word_lt_0w_typed" "word_lt_0w";
val _ = emit_exported "word_sub_lt_typed" "word_sub_lt";
(* num_from_hex_string facts *)
val _ = emit_exported "num_from_hex_string_length_2_typed" "num_from_hex_string_length_2";
val _ = emit_exported "num_from_hex_string_leading_0_typed" "num_from_hex_string_leading_0";
val _ = emit_exported "num_from_hex_string_length_2_less_16_typed" "num_from_hex_string_length_2_less_16";
val _ = emit_exported "num_from_hex_string_num_to_hex_string_typed" "num_from_hex_string_num_to_hex_string";
