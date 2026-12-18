load "preamble";
load "miscTheory";
open bossLib HolKernel Parse preamble miscTheory;
fun print_eval label q = (print label; print "="; print_term (rconc (EVAL q)); print "\n");
fun show_thm label th =
  if null (hyp th) then (print label; print "="; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val m = ``(\ (a:1 word). (0w:8 word))``;
val w = ``asm_write_bytearray (0w:1 word) [1w;2w;3w] ^m``;
val _ = print_eval "wa_empty" ``asm_write_bytearray (0w:1 word) [] ^m``;
val _ = print_eval "wa_wrap0" ``^w (0w:1 word)``;
val _ = print_eval "wa_wrap1" ``^w (1w:1 word)``;
val _ = print_eval "wa_wrap255" ``^w (255w:1 word)``;
val _ = show_thm "asm_write_bytearray_id_typed" miscTheory.asm_write_bytearray_id;
val _ = show_thm "asm_write_bytearray_unchanged_alt_typed" miscTheory.asm_write_bytearray_unchanged_alt;
val _ = show_thm "asm_write_bytearray_EL_typed" miscTheory.asm_write_bytearray_EL;
val _ = show_thm "asm_write_bytearray_unchanged_typed" miscTheory.asm_write_bytearray_unchanged;
val _ = show_thm "asm_write_bytearray_append_typed" miscTheory.asm_write_bytearray_append;
