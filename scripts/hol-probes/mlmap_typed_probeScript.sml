(* Typed captures for CakeML's mlmap wrapper over balanced_map (task 273). *)
load "mlmapTheory";
open HolKernel Parse boolLib bossLib;
open mlmapTheory;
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
        print "\n")
  end;

fun emit_exported label name =
  case DB.lookup {Thy="mlmap",Name=name} of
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

val source_lines =
  String.fields (fn c => c = #"\n") (source_text_of "basis/pure/mlmapScript.sml");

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

val _ = dt_label "map_typed" "map";
val _ = emit_exported "lookup_def_typed" "lookup_def";
val _ = emit_exported "insert_def_typed" "insert_def";
val _ = emit_exported "delete_def_typed" "delete_def";
val _ = emit_exported "null_def_typed" "null_def";
val _ = emit_exported "size_def_typed" "size_def";
val _ = emit_exported "empty_def_typed" "empty_def";
val _ = emit_exported "union_def_typed" "union_def";
val _ = emit_exported "unionWith_def_typed" "unionWith_def";
val _ = emit_exported "unionWithKey_def_typed" "unionWithKey_def";
val _ = emit_exported "foldrWithKey_def_typed" "foldrWithKey_def";
val _ = emit_exported "filter_def_typed" "filter_def";
val _ = emit_exported "filterWithKey_def_typed" "filterWithKey_def";
val _ = emit_exported "map_def_typed" "map_def";
val _ = emit_exported "mapWithKey_def_typed" "mapWithKey_def";
val _ = emit_exported "toAscList_def_typed" "toAscList_def";
val _ = emit_exported "all_def_typed" "all_def";
val _ = emit_exported "exists_def_typed" "exists_def";
val _ = emit_exported "member_def_typed" "member_def";
val _ = emit_exported "singleton_def_typed" "singleton_def";
val _ = emit_exported "cmp_of_def_typed" "cmp_of_def";
val _ = emit_exported "cmp_of_insert_typed" "cmp_of_insert";
val _ = emit_exported "cmp_of_delete_typed" "cmp_of_delete";
val _ = emit_exported "cmp_of_empty_typed" "cmp_of_empty";
val _ = emit_exported "lookup_delete_typed" "lookup_delete";
val _ = capture "fmap_FLOOKUP_EQ_typed" "fmap_FLOOKUP_EQ";
val _ = emit_exported "delete_thm_typed" "delete_thm";
val _ = emit_exported "union_thm_typed" "union_thm";
val _ = emit_exported "FMERGE_WITH_KEY_MAP_KEYS_typed" "FMERGE_WITH_KEY_MAP_KEYS";
val _ = emit_exported "unionWithKey_thm_typed" "unionWithKey_thm";
val _ = emit_exported "unionWith_thm_typed" "unionWith_thm";
val _ = emit_exported "all_thm_typed" "all_thm";
val _ = emit_exported "exists_thm_typed" "exists_thm";
val _ = emit_exported "FDIFF_MAP_KEYS_typed" "FDIFF_MAP_KEYS";
val _ = emit_exported "filterWithKey_thm_typed" "filterWithKey_thm";
val _ = emit_exported "filter_thm_typed" "filter_thm";
val _ = emit_exported "filterWithKey_all_typed" "filterWithKey_all";
val _ = emit_exported "MAP_FST_toAscList_typed" "MAP_FST_toAscList";
val _ = emit_exported "MEM_toAscList_typed" "MEM_toAscList";
