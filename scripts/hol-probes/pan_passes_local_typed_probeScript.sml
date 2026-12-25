(* Typed captures for the local helper theorems of pan_passesScript.sml.
   The local theorems are read from the pinned source text and parsed with
   their inferred types. *)
load "preamble";
load "pan_passesTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open pan_passesTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => (case OS.Process.getEnv "FLAPJACK_HOL_PROBE_DIR" of
      SOME p => OS.Path.concat (OS.Path.dir (OS.Path.dir p), "cakeml")
    | NONE => raise Fail ("CAKEML or FLAPJACK_HOL_PROBE_DIR is required"));

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_cake, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_text = source_text_of "pancake/pan_passesScript.sml";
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

fun capture label name =
  let val tm = Parse.Term [QUOTE (statement_of name)]
  in (print (label ^ "="); print_term tm; print "\n") end;

fun emit_theory label name =
  case DB.lookup {Thy = "pan_passes", Name = name} of
    NONE => raise Fail ("missing exported declaration " ^ name)
  | SOME (th, _) =>
      (print (label ^ "=");
       app (fn h => (print_term h; print " ==> ")) (hyp th);
       print_term (concl th);
       print "\n");

val _ = capture "MAP2_MAP_typed" "MAP2_MAP";
val _ = capture "MAP_MAP2_typed" "MAP_MAP2";
val _ = capture "make_funcs_MAP_typed" "make_funcs_MAP";
val _ = emit_theory "pan_to_target_all_def_typed" "pan_to_target_all_def";
val _ = emit_theory "compile_prog_eq_pan_to_target_all_typed"
    "compile_prog_eq_pan_to_target_all";
val _ = emit_theory "opsize_to_display_def_typed" "opsize_to_display_def";
val _ = emit_theory "insert_es_def_typed" "insert_es_def";
val _ = emit_theory "varkind_to_str_def_typed" "varkind_to_str_def";
val _ = emit_theory "primop_to_display_def_typed" "primop_to_display_def";
val _ = emit_theory "pan_exp_to_display_def_typed" "pan_exp_to_display_def";
val _ = emit_theory "dest_annot_def_typed" "dest_annot_def";
val _ = emit_theory "pan_seqs_def_typed" "pan_seqs_def";
val _ = capture "MEM_append_pan_seqs_typed" "MEM_append_pan_seqs";
val _ = emit_theory "pan_prog_to_display_def_typed" "pan_prog_to_display_def";
val _ = emit_theory "pan_fun_to_display_def_typed" "pan_fun_to_display_def";
val _ = emit_theory "pan_to_strs_def_typed" "pan_to_strs_def";
val _ = emit_theory "crep_exp_to_display_def_typed" "crep_exp_to_display_def";
val _ = emit_theory "crep_seqs_def_typed" "crep_seqs_def";
val _ = capture "MEM_append_crep_seqs_typed" "MEM_append_crep_seqs";
val _ = emit_theory "crep_prog_to_display_def_typed" "crep_prog_to_display_def";
val _ = emit_theory "crep_fun_to_display_def_typed" "crep_fun_to_display_def";
val _ = emit_theory "crep_to_strs_def_typed" "crep_to_strs_def";
val _ = emit_theory "loop_exp_to_display_def_typed" "loop_exp_to_display_def";
val _ = emit_theory "loop_seqs_def_typed" "loop_seqs_def";
val _ = capture "MEM_append_loop_seqs_typed" "MEM_append_loop_seqs";
val _ = emit_theory "loop_prog_to_display_def_typed" "loop_prog_to_display_def";
val _ = emit_theory "loop_fun_to_display_def_typed" "loop_fun_to_display_def";
val _ = emit_theory "loop_to_strs_def_typed" "loop_to_strs_def";
val _ = emit_theory "any_pan_prog_pp_def_typed" "any_pan_prog_pp_def";
val _ = emit_theory "pan_compile_tap_def_typed" "pan_compile_tap_def";
val _ = emit_theory "compile_alt_typed" "compile_alt";

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n :: ns) =
      case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0, 1, 2, 3, 4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; "
          (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

val _ = dt_label "any_pan_prog_typed" "any_pan_prog";
