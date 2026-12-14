(* Typed captures for the monadic encoder's rolling-hash definitions
   (cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml). *)
load "monadic_encTheory";
open HolKernel Parse boolLib bossLib monadic_encTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "monadic_enc", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in monadic_enc>\n");

val _ = emit "monadic_enc_hash_reg_imm_def_typed" "hash_reg_imm_def";
val _ = emit "monadic_enc_hash_binop_def_typed" "hash_binop_def";
val _ = emit "monadic_enc_hash_cmp_def_typed" "hash_cmp_def";
val _ = emit "monadic_enc_hash_shift_def_typed" "hash_shift_def";
val _ = emit "monadic_enc_hash_memop_def_typed" "hash_memop_def";
val _ = emit "monadic_enc_roll_hash_def_typed" "roll_hash_def";
val _ = emit "monadic_enc_hash_arith_def_typed" "hash_arith_def";
val _ = emit "monadic_enc_hash_fp_def_typed" "hash_fp_def";
val _ = emit "monadic_enc_hash_inst_def_typed" "hash_inst_def";
val _ = emit "monadic_enc_hash_asm_def_typed" "hash_asm_def";
