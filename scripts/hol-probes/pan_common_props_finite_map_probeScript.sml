(* Typed original statements for the pan_commonProps finite-map predicates and
   the zip/FUPDATE_LIST lookup lemma (pan_commonPropsScript.sml:8-24, :244-251).
   These captures support source review of the exact-carrier Lean twins; they do
   not establish HOL-to-Lean equivalence. *)
load "bossLib";
load "preamble";
load "pan_commonPropsTheory";
open bossLib;
open HolKernel Parse;
open preamble;
open pan_commonPropsTheory;

val _ = (print "ctxt_max_def_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl ctxt_max_def);
  print "\n");
val _ = (print "ctxt_max_def_hypotheses=";
  print (Int.toString (length (hyp ctxt_max_def))); print "\n");

val _ = (print "no_overlap_def_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl no_overlap_def);
  print "\n");
val _ = (print "no_overlap_def_hypotheses=";
  print (Int.toString (length (hyp no_overlap_def))); print "\n");

val _ = (print "update_eq_zip_flookup_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl update_eq_zip_flookup);
  print "\n");
val _ = (print "update_eq_zip_flookup_hypotheses=";
  print (Int.toString (length (hyp update_eq_zip_flookup))); print "\n");

val _ = (print "opt_mmap_some_eq_zip_flookup_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl opt_mmap_some_eq_zip_flookup);
  print "\n");
val _ = (print "opt_mmap_some_eq_zip_flookup_hypotheses=";
  print (Int.toString (length (hyp opt_mmap_some_eq_zip_flookup))); print "\n");

val _ = (print "opt_mmap_disj_zip_flookup_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl opt_mmap_disj_zip_flookup);
  print "\n");
val _ = (print "opt_mmap_disj_zip_flookup_hypotheses=";
  print (Int.toString (length (hyp opt_mmap_disj_zip_flookup))); print "\n");

val _ = (print "fm_empty_zip_alist_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl fm_empty_zip_alist);
  print "\n");
val _ = (print "fm_empty_zip_alist_hypotheses=";
  print (Int.toString (length (hyp fm_empty_zip_alist))); print "\n");

val _ = (print "fm_empty_zip_flookup_typed=";
  Lib.with_flag (Globals.show_types, true) print_term (concl fm_empty_zip_flookup);
  print "\n");
val _ = (print "fm_empty_zip_flookup_hypotheses=";
  print (Int.toString (length (hyp fm_empty_zip_flookup))); print "\n");

val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => (case OS.Process.getEnv "FLAPJACK_HOL_PROBE_DIR" of
      SOME p => OS.Path.concat (OS.Path.dir (OS.Path.dir p), "cakeml")
    | NONE => raise Fail "CAKEML or FLAPJACK_HOL_PROBE_DIR is required");
val source_stream = TextIO.openIn
  (OS.Path.concat (source_cake,
    "pancake/semantics/pan_commonPropsScript.sml"));
val source_text = TextIO.inputAll source_stream;
val _ = TextIO.closeIn source_stream;

fun after_prefix pre s =
  case Substring.position pre (Substring.full s) of
    (_, rest) => if Substring.isEmpty rest then raise Fail ("missing " ^ pre)
                 else Substring.string (Substring.triml (String.size pre) rest);

val local_rest =
  after_prefix "Theorem FUPDATE_LIST_APPLY_NOT_MEM_ZIP[local]:\n" source_text;
val (local_stmt, _) = Substring.position "\nProof" (Substring.full local_rest);
val local_tm = Parse.Term [QUOTE (Substring.string local_stmt)];
val _ = (print "FUPDATE_LIST_APPLY_NOT_MEM_ZIP_typed=";
  Lib.with_flag (Globals.show_types, true) print_term local_tm;
  print "\n");
