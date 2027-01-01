load "preamble";
load "inferPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open inferPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="inferProps",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

fun emit_as label th = emit label th;

fun fetch_other (thy,name) =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail ("missing export " ^ thy ^ ":" ^ name)
  | SOME (th,_) => th;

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

val source_text = source_text_of "compiler/inference/inferPropsScript.sml";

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

fun capture_dt label ty =
  let
    val cs = TypeBase.constructors_of ty
  in
    print (label ^ "=");
    print (String.concatWith "; "
      (map (fn c => let val (n,t) = dest_const c
         in n ^ ":" ^ type_to_string t end) cs));
    print "\n"
  end;


val _ = capture "st_ex_return_success_typed" "st_ex_return_success";
val _ = capture "st_ex_bind_success_typed" "st_ex_bind_success";
val _ = capture "st_ex_ignore_bind_success_typed" "st_ex_ignore_bind_success";
val _ = capture "failwith_success_typed" "failwith_success";
val _ = capture "guard_success_typed" "guard_success";
val _ = capture "lookup_st_ex_success_typed" "lookup_st_ex_success";
val _ = capture "apply_subst_success_typed" "apply_subst_success";
val _ = capture "fresh_uvar_success_typed" "fresh_uvar_success";
val _ = capture "get_next_uvar_success_typed" "get_next_uvar_success";
val _ = capture "option_case_eq_typed" "option_case_eq";
val _ = capture "check_s_more_typed" "check_s_more";
val _ = capture "init_infer_state_wfs_typed" "init_infer_state_wfs";
val _ = emit_exported "t_walkstar_no_vars_typed" "t_walkstar_no_vars";
val _ = emit_exported "t_walkstar_check_typed" "t_walkstar_check";
val _ = emit_exported "t_walkstar_uncheck_typed" "t_walkstar_uncheck";
val _ = capture "check_t_infer_db_subst_typed" "check_t_infer_db_subst";
val _ = capture "check_t_infer_db_subst2_typed" "check_t_infer_db_subst2";
val _ = emit_exported "check_t_walkstar_typed" "check_t_walkstar";
val _ = emit_exported "check_env_letrec_lem_typed" "check_env_letrec_lem";
val _ = capture "check_env_letrec_lem2_typed" "check_env_letrec_lem2";
val _ = emit_exported "t_vwalk_set_tids_typed" "t_vwalk_set_tids";
val _ = emit_exported "t_walk_set_tids_typed" "t_walk_set_tids";
val _ = emit_exported "t_walkstar_set_tids_typed" "t_walkstar_set_tids";
val _ = emit_exported "t_walkstar_db_subst_typed" "t_walkstar_db_subst";
val _ = emit_exported "infer_de_bruijn_subst_infer_subst_walkstar_typed" "infer_deBruijn_subst_infer_subst_walkstar";
val _ = emit_exported "check_t_subst_typed" "check_t_subst";
val _ = capture "check_freevars_more_append_typed" "check_freevars_more_append";
val _ = emit_exported "type_name_check_subst_success_typed" "type_name_check_subst_success";
val _ = emit_exported "check_ctor_types_success_typed" "check_ctor_types_success";
val _ = emit_exported "check_ctors_success_typed" "check_ctors_success";
val _ = emit_exported "check_type_definition_success_typed" "check_type_definition_success";
val _ = capture "check_infer_type_subst_typed" "check_infer_type_subst";
val _ = emit_exported "type_name_check_subst_thm_typed" "type_name_check_subst_thm";
val _ = emit_exported "type_name_check_subst_comp_thm_typed" "type_name_check_subst_comp_thm";
val _ = emit_exported "generalise_subst_typed" "generalise_subst";
val _ = emit_exported "generalise_subst_empty_typed" "generalise_subst_empty";
val _ = capture "add_constraints_success_typed" "add_constraints_success";
val _ = emit_exported "t_unify_set_tids_typed" "t_unify_set_tids";
val _ = emit_exported "pure_add_constraints_set_tids_typed" "pure_add_constraints_set_tids";
val _ = emit_exported "infer_p_inf_set_tids_typed" "infer_p_inf_set_tids";
val _ = emit_exported "constrain_op_set_tids_typed" "constrain_op_set_tids";
val _ = emit_exported "infer_e_inf_set_tids_typed" "infer_e_inf_set_tids";
val _ = emit_exported "generalise_inf_set_tids_typed" "generalise_inf_set_tids";
val _ = emit_exported "infer_d_inf_set_tids_typed" "infer_d_inf_set_tids";
