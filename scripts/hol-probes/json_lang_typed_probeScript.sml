(* Typed source declarations for jsonLang (task 273).

   concat_with_def (:26), printable_def (:32) and n_rev_hex_digs (:42) are the
   self-contained jsonLang helpers ported as jsonConcatWith, printable and
   nRevHexDigs over the reviewed MlString/HolChar carriers.  encode_str (:48)
   and the mutually recursive json_to_mlstring/mem_to_string (:57) are captured
   too; their Lean counterparts live in Flapjack/Compiler/Backend/JsonLang.lean
   over the same carriers plus the obj datatype (whose HOL shape is quoted in
   the manifest note, datatypes have no typed capture).
*)
load "preamble";
load "jsonLangTheory";
open HolKernel Parse boolLib bossLib;
open preamble jsonLangTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="jsonLang",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by jsonLang")
  | SOME (th,_) => show label th;

val _ = emit "concat_with_def_typed" "concat_with_def";
val _ = emit "printable_def_typed" "printable_def";
val _ = emit "n_rev_hex_digs_typed" "n_rev_hex_digs";
val _ = emit "encode_str_def_typed" "encode_str_def";
val _ = emit "json_to_mlstring_def_typed" "json_to_mlstring_def";
