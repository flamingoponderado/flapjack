(* Typed captures for the HOL itreeScript declarations the itree_semantics
   port needs: the Div-carrying path carrier's constructor laws, case laws and
   itree_unfold_err.  The rep-level definitions are deleted from the theory
   export, so they are replayed from the pinned source text with show_types
   on. *)
load "preamble";
load "itreeTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open itreeTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]); print "\n");

val repc = Term.prim_mk_const {Thy = "itree", Name = "itree_rep"};
val absc = Term.prim_mk_const {Thy = "itree", Name = "itree_abs"};
val retrepc = Term.prim_mk_const {Thy = "itree", Name = "Ret_rep"};
val divrepc = Term.prim_mk_const {Thy = "itree", Name = "Div_rep"};
val visrepc = Term.prim_mk_const {Thy = "itree", Name = "Vis_rep"};
val retc = Term.prim_mk_const {Thy = "itree", Name = "Ret"};
val divc = Term.prim_mk_const {Thy = "itree", Name = "Div"};
val visc = Term.prim_mk_const {Thy = "itree", Name = "Vis"};
val pathokc = Term.prim_mk_const {Thy = "itree", Name = "path_ok"};
val repokc = Term.prim_mk_const {Thy = "itree", Name = "itree_rep_ok"};
val unfpathc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold_path"};
val unfc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold"};
val unflowerrcpathc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold_err_path"};
val unflowerrc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold_err"};
val itreecasec = Term.prim_mk_const {Thy = "itree", Name = "itree_CASE"};
val _ = List.app Parse.overload_on
  [("itree_rep", repc), ("itree_abs", absc), ("Ret_rep", retrepc),
   ("Div_rep", divrepc), ("Vis_rep", visrepc), ("Ret", retc),
   ("Div", divc), ("Vis", visc), ("path_ok", pathokc),
   ("itree_rep_ok", repokc), ("itree_unfold_path", unfpathc),
   ("itree_unfold", unfc),
   ("itree_unfold_err_path", unflowerrcpathc),
   ("itree_unfold_err", unflowerrc), ("itree_CASE", itreecasec)];

val _ = Parse.temp_thytype_abbrev
  ({Thy = "itree", Name = "itree_rep"},
   ``:'a list -> ('e,'r) itree_el``, false);

val source_hol = case OS.Process.getEnv "FLAPJACK_HOL_PROBE_DIR" of
    SOME p => OS.Path.concat (OS.Path.dir (OS.Path.dir p), "HOL")
  | NONE => (case OS.Process.getEnv "HOL4" of
      SOME p => p
    | NONE => raise Fail ("FLAPJACK_HOL_PROBE_DIR or HOL4 is required"));

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (source_hol, relpath))
    val text = TextIO.inputAll stream
    val _ = TextIO.closeIn stream
  in text end;

val source_text = source_text_of "src/coalgebras/itreeScript.sml";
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

fun expand_antiquot s =
  let
    fun go [] = []
      | go (#"^" :: #"f" :: rest) = #"f" :: go rest
      | go (c :: rest) = c :: go rest
  in String.implode (go (String.explode s)) end;

fun replay_source label name =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE (expand_antiquot (statement_of name))]);
   print "\n");

val _ = replay "path_ok_def_typed"
  "!(path :'a list) (f :'a list -> ('e,'r) itree_el). \
   \ path_ok path f <=> \
   \ !(xs :'a list) (y :'a) (ys :'a list). \
   \   path = xs ++ y::ys ==> f xs <> Stuck /\\ !(z :'r). f xs <> Return z";

val _ = replay "itree_rep_ok_def_typed"
  "!(f :'a list -> ('e,'r) itree_el). \
   \ itree_rep_ok f <=> \
   \ !(path :'a list). ~path_ok path f ==> f path = Return (ARB :'r)";

val _ = replay "Ret_rep_def_typed"
  "!(x :'r). Ret_rep x = \
   \ \(path :'a list). if path = [] then Return x else Return (ARB :'r)";

val _ = replay "Div_rep_def_typed"
  "Div_rep = \
   \ \(path :'a list). if path = [] then Stuck else Return (ARB :'r)";

val _ = replay "Vis_rep_def_typed"
  "!(e :'e) (g :'a -> 'a list -> ('e,'r) itree_el). \
   \ Vis_rep e g = \
   \ \(path :'a list). case path of [] => Event e | (a::rest) => g a rest";

val _ = replay "Ret_def_typed" "!(x :'r). Ret x = itree_abs (Ret_rep x)";
val _ = replay "Div_def_typed" "Div = itree_abs Div_rep";
val _ = replay "Vis_def_typed"
  "!(e :'e) (g :'a -> ('a,'e,'r) itree). \
   \ Vis e g = itree_abs (Vis_rep e (itree_rep o g))";

val _ = replay "itree_unfold_path_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) (seed :'seed) \
   \ (rest :'a list) (n :'a). \
   \ (itree_unfold_path f seed ([] :'a list) = \
   \   case f seed of Ret' r => (Return r : ('e,'r) itree_el) | Div' => Stuck \
   \     | Vis' e g => Event e) /\\ \
   \ (itree_unfold_path f seed (n::rest) = \
   \   case f seed of \
   \     Ret' r => Return (ARB :'r) | Div' => Return (ARB :'r) \
   \   | Vis' e g => itree_unfold_path f (g n) rest)";

val _ = replay "itree_unfold_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) (seed :'seed). \
   \ itree_unfold f seed = itree_abs (itree_unfold_path f seed)";

val _ = replay_source "itree_unfold_err_path_def_typed"
  "itree_unfold_err_path_def";

val _ = replay_source "itree_unfold_err_def_typed" "itree_unfold_err";

val _ = replay "itree_CASE_def_typed"
  "!(t :('a,'e,'r) itree) ret div vis. \
   \ itree_CASE t ret div vis = \
   \   case itree_rep t [] of \
   \     Return r => ret r \
   \   | Stuck => div \
   \   | Event e => vis e (\(a :'a). itree_abs (\path. itree_rep t (a::path)))";

val _ = emit "Ret_11_typed" itreeTheory.Ret_11;
val _ = emit "Vis_11_typed" itreeTheory.Vis_11;
val _ = emit "itree_11_typed" itreeTheory.itree_11;
val _ = emit "itree_distinct_typed" itreeTheory.itree_distinct;
val _ = emit "itree_cases_typed" itreeTheory.itree_cases;
val _ = emit "itree_CASE_typed" itreeTheory.itree_CASE;
val _ = emit "itree_CASE_eq_typed" itreeTheory.itree_CASE_eq;
val _ = emit "itree_unfold_typed" itreeTheory.itree_unfold;
val _ = emit "itree_unfold_err_typed" itreeTheory.itree_unfold_err;

fun emitDatatype label ty =
  let
    val cs = TypeBase.constructors_of ty
    val parts = List.map (fn c =>
      let val (n, t) = dest_const c
      in n ^ ":" ^ type_to_string t end) cs
  in
    print (label ^ "=");
    print (String.concatWith "; " parts);
    print "\n"
  end;

val _ = emitDatatype "itree_el_typed" ``:('e,'r) itree$itree_el``;
val _ = emitDatatype "itree_next_typed" ``:('a,'e,'r,'seed) itree$itree_next``;

val _ = replay "itree_el_def_original_typed"
  "!(t :('a,'e,'r) itree) (a :'a) (ns :'a list). \
   \ (itree_el t ([] :'a list) = \
   \   itree_CASE t (\\r. Return r) Stuck (\\e g. Event e)) /\\ \
   \ (itree_el t (a::ns) = \
   \   itree_CASE t (\\r. Return (ARB :'r)) (Return (ARB :'r)) \
   \     (\\e g. itree_el (g a) ns))";

val _ = emit "itree_CASE_elim_typed" itreeTheory.itree_CASE_elim;
val _ = emit "itree_el_def_typed" itreeTheory.itree_el_def;
val _ = emit "itree_el_eqv_typed" itreeTheory.itree_el_eqv;
val _ = emit "itree_bisimulation_typed" itreeTheory.itree_bisimulation;
val _ = emit "itree_CASE_cong_typed" itreeTheory.itree_CASE_cong;
val _ = emit "datatype_itree_typed" itreeTheory.datatype_itree;

val _ = emit "iflat_def_typed" itreeTheory.iflat_def;
val _ = emit "iflat_div_typed" itreeTheory.iflat_div;
val _ = emit "iflat_ret_typed" itreeTheory.iflat_ret;
val _ = emit "iflat_vis_typed" itreeTheory.iflat_vis;
val _ = emit "iflat_eq_ret_typed" itreeTheory.iflat_eq_ret;
val _ = emit "iflat_eq_vis_typed" itreeTheory.iflat_eq_vis;
val _ = emit "iflat_eq_div_typed" itreeTheory.iflat_eq_div;

val _ = emit "imap_def_typed" itreeTheory.imap_def;
val _ = emit "imap_ret_typed" itreeTheory.imap_ret;
val _ = emit "imap_div_typed" itreeTheory.imap_div;
val _ = emit "imap_vis_typed" itreeTheory.imap_vis;
val _ = emit "imap_eq_ret_typed" itreeTheory.imap_eq_ret;
val _ = emit "imap_eq_vis_typed" itreeTheory.imap_eq_vis;
val _ = emit "imap_eq_div_typed" itreeTheory.imap_eq_div;
val _ = emit "imap_id_typed" itreeTheory.imap_id;
val _ = emit "imap_composition_typed" itreeTheory.imap_composition;

val _ = emit "ibind_def_typed" itreeTheory.ibind_def;
val _ = emit "ibind_left_id_typed" itreeTheory.ibind_left_id;
val _ = emit "ibind_right_id_typed" itreeTheory.ibind_right_id;
val _ = emit "ibind_eq_ret_typed" itreeTheory.ibind_eq_ret;
val _ = emit "ibind_eq_div_typed" itreeTheory.ibind_eq_div;
val _ = emit "ibind_eq_vis_typed" itreeTheory.ibind_eq_vis;
val _ = emit "ibind_assoc_typed" itreeTheory.ibind_assoc;

val _ = emit "iset_rules_typed" itreeTheory.iset_rules;
val _ = emit "iset_ind_typed" itreeTheory.iset_ind;
val _ = emit "iset_cases_typed" itreeTheory.iset_cases;
val _ = emit "iset_thm_typed" itreeTheory.iset_thm;

val _ = emit "ifinite_rules_typed" itreeTheory.ifinite_rules;
val _ = emit "ifinite_ind_typed" itreeTheory.ifinite_ind;
val _ = emit "ifinite_cases_typed" itreeTheory.ifinite_cases;

val _ = emit "itruncate_def_typed" itreeTheory.itruncate_def;
val _ = emit "itruncate_ret_typed" itreeTheory.itruncate_ret;
val _ = emit "itruncate_implies_ifinite_typed" itreeTheory.itruncate_implies_ifinite;
val _ = emit "iset_truncate_typed" itreeTheory.iset_truncate;
val _ = emit "iset_flat_1_typed" itreeTheory.iset_flat_1;
val _ = emit "iset_flat_2_typed" itreeTheory.iset_flat_2;
val _ = emit "iset_flat_typed" itreeTheory.iset_flat;
val _ = emit "iset_map_1_typed" itreeTheory.iset_map_1;
val _ = emit "iset_map_2_typed" itreeTheory.iset_map_2;
val _ = emit "iset_map_typed" itreeTheory.iset_map;

val _ = emit "at_path_rules_typed" itreeTheory.at_path_rules;
val _ = emit "at_path_ind_typed" itreeTheory.at_path_ind;
val _ = emit "at_path_cases_typed" itreeTheory.at_path_cases;
val _ = emit "at_path_thm_typed" itreeTheory.at_path_thm;
val _ = emit "at_path_implies_iset_typed" itreeTheory.at_path_implies_iset;
val _ = emit "iset_iff_exists_path_typed" itreeTheory.iset_iff_exists_path;

val _ = emit "ievery_rules_typed" itreeTheory.ievery_rules;
val _ = emit "ievery_coind_typed" itreeTheory.ievery_coind;
val _ = emit "ievery_cases_typed" itreeTheory.ievery_cases;
val _ = emit "ievery_thm_typed" itreeTheory.ievery_thm;
val _ = emit "iexists_rules_typed" itreeTheory.iexists_rules;
val _ = emit "iexists_ind_typed" itreeTheory.iexists_ind;
val _ = emit "iexists_cases_typed" itreeTheory.iexists_cases;
val _ = emit "iexists_thm_typed" itreeTheory.iexists_thm;
val _ = emit "not_ievery_exists_typed" itreeTheory.not_ievery_exists;
val _ = emit "ievery_set_typed" itreeTheory.ievery_set;
val _ = emit "iexists_set_typed" itreeTheory.iexists_set;

(* Local rep-level declarations are not exported to the theory DB; replay
   their source statements verbatim with show_types on. *)
val _ = replay_source "type_inhabited_typed" "type_inhabited";
val _ = replay_source "itree_rep_ok_itree_rep_typed" "itree_rep_ok_itree_rep";
val _ = replay_source "itree_abs_11_typed" "itree_abs_11";
val _ = replay_source "itree_rep_11_typed" "itree_rep_11";
val _ = replay_source "itree_rep_ok_Ret_typed" "itree_rep_ok_Ret";
val _ = replay_source "itree_rep_ok_Div_typed" "itree_rep_ok_Div";
val _ = replay_source "itree_rep_ok_Vis_typed" "itree_rep_ok_Vis";
val _ = replay_source "Ret_rep_11_typed" "Ret_rep_11";
val _ = replay_source "Vis_rep_11_typed" "Vis_rep_11";
val _ = replay_source "itree_all_distinct_typed" "itree_all_distinct";
val _ = replay_source "rep_exists_typed" "rep_exists";
val _ = replay_source "itree_rep_abs_itree_unfold_path_typed"
  "itree_rep_abs_itree_unfold_path";
val _ = replay_source "itree_rep_abs_itree_unfold_err_path_typed"
  "itree_rep_abs_itree_unfold_err_path";
