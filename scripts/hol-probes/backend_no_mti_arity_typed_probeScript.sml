(* Typed captures for the backendProofScript no_mti arity lemmas (PR backend
   no_mti_IMP_obeys_max_app / EVERY_no_mti_IMP_obeys_max_app). backendProofTheory
   is not built, so both statements are typed source parses (the literal text
   between the `Theorem` header and `Proof`) in the loaded closPropsTheory
   context, which supplies no_mti/obeys_max_app/EVERY. They are not re-proved. *)
load "preamble"; load "closPropsTheory";
open HolKernel Parse boolLib bossLib preamble closPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;
val source_cake = case OS.Process.getEnv "CAKEML" of
    SOME p => p
  | NONE => (case OS.Process.getEnv "FLAPJACK_HOL_PROBE_DIR" of
      SOME p => OS.Path.concat (OS.Path.dir (OS.Path.dir p), "cakeml")
    | NONE => raise Fail "CAKEML or FLAPJACK_HOL_PROBE_DIR is required");
fun read_source rel =
  let val st = TextIO.openIn (OS.Path.concat (source_cake, rel))
      val tx = TextIO.inputAll st
  in (TextIO.closeIn st; tx) end;
fun after_prefix pre s =
  case (Substring.position pre (Substring.full s)) of
    (_, rest) => if Substring.isEmpty rest then raise Fail ("missing " ^ pre)
                 else Substring.string (Substring.triml (String.size pre) rest);
fun statement_of source header =
  let
    val rest = after_prefix header source
    val body = after_prefix ":\n" rest
    val (stmt, _) = Substring.position "\nProof" (Substring.full body)
  in Substring.string stmt end;
val src = read_source "compiler/backend/proofs/backendProofScript.sml";
val _ = (print "no_mti_IMP_obeys_max_app_typed=";
  print_term (Parse.Term [QUOTE (statement_of src "\nTheorem no_mti_IMP_obeys_max_app")]);
  print "\n");
val _ = (print "EVERY_no_mti_IMP_obeys_max_app_typed=";
  print_term (Parse.Term [QUOTE (statement_of src "\nTheorem EVERY_no_mti_IMP_obeys_max_app")]);
  print "\n");
