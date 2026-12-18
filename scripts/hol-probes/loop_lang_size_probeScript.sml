(* Direct HOL oracle for the *generated* datatype size functions of loopLang.

   HOL's `Datatype` command generates `exp_size`/`exp1_size` for
   cakeml/pancake/loopLangScript.sml:44-52 (`exp`).  They are not textual
   source declarations (`Definition`/`Theorem`), so `scripts/check-hol-refs.py`
   cannot resolve them and the Lean transcriptions cannot carry an `@[hol]`
   tag.  `Theorem MEM_IMP_exp_size` (loopLangScript.sml:64-70) is stated over
   them, so its exact equations are printed here from the real CakeML
   `loopLangTheory`, together with concrete `EVAL` rows.  Regenerate with:

     CAKEML=<built CakeML checkout> \
       HOL_PROBE_ONLY=loop_lang_size_probeScript.sml scripts/hol-probes/regenerate.sh *)

load "bossLib";
load "preamble";
load "loopLangTheory";
open bossLib;
open HolKernel Parse;
open preamble;
open loopLangTheory;

fun print_thm label th =
  (
    print (label ^ "=");
    print_term (concl th);
    print "\n"
  );

val () = print_thm "exp_size_def" (fetch "loopLang" "exp_size_def");
val () = print_thm "MEM_IMP_exp_size" (fetch "loopLang" "MEM_IMP_exp_size");

fun print_eval label q =
  let
    val th = EVAL q
  in
    print (label ^ "=");
    print_term (rconc th);
    print "\n"
  end;

val e_const = ``(loopLang$Const (7w : 8 word) : 8 loopLang$exp)``;
val e_var = ``(loopLang$Var 3 : 8 loopLang$exp)``;
val e_lookup = ``(loopLang$Lookup (3w : 5 word) : 8 loopLang$exp)``;
val e_load = ``loopLang$Load (loopLang$Const (7w : 8 word))``;
val e_op =
  ``loopLang$Op asm$Add [loopLang$Const (1w : 8 word); loopLang$Const (2w : 8 word)]``;
val e_shift =
  ``loopLang$Shift ast$Lsl (loopLang$Const (1w : 8 word))
     (loopLang$Const (2w : 8 word))``;
val e_base = ``(loopLang$BaseAddr : 8 loopLang$exp)``;
val e_top = ``(loopLang$TopAddr : 8 loopLang$exp)``;
val es_two = ``[loopLang$Const (1w : 8 word); loopLang$BaseAddr]``;

val () = print_eval "exp_size_const" ``exp_size (K 0) ^e_const``;
val () = print_eval "exp_size_var" ``exp_size (K 0) ^e_var``;
val () = print_eval "exp_size_lookup" ``exp_size (K 0) ^e_lookup``;
val () = print_eval "exp_size_load" ``exp_size (K 0) ^e_load``;
val () = print_eval "exp_size_op" ``exp_size (K 0) ^e_op``;
val () = print_eval "exp_size_shift" ``exp_size (K 0) ^e_shift``;
val () = print_eval "exp_size_base" ``exp_size (K 0) ^e_base``;
val () = print_eval "exp_size_top" ``exp_size (K 0) ^e_top``;
val () = print_eval "exp1_size_two" ``exp1_size (K 0) ^es_two``;

val () = print "DONE\n";
