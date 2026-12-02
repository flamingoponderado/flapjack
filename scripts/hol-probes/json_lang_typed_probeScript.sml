(* Typed source declarations for jsonLang (task 273).

   concat_with_def (:26), printable_def (:32) and n_rev_hex_digs (:42) are the
   self-contained jsonLang helpers ported as jsonConcatWith, printable and
   nRevHexDigs over the reviewed MlString/HolChar carriers.  encode_str and
   json_to_mlstring additionally need the obj datatype and int toString, so
   they are not captured here.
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
