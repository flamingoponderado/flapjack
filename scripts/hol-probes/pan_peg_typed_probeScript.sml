(* Typed captures for cakeml/pancake/parser/panPEGScript.sml. *)
load "panPEGTheory";
open HolKernel Parse boolLib bossLib;
open panPEGTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "panPEG", Name = name} of
    SOME (th, _) => show label th
  | NONE => raise Fail ("missing panPEG declaration " ^ name);

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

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

val _ = dt_label "pancakeNT_typed" "pancakeNT";
val _ = emit "mknt_def_typed" "mknt_def";
val _ = emit "mkleaf_def_typed" "mkleaf_def";
val _ = emit "mknode_def_typed" "mknode_def";
val _ = emit "mksubtree_def_typed" "mksubtree_def";
val _ = emit "consume_tok_def_typed" "consume_tok_def";
val _ = emit "keep_tok_def_typed" "keep_tok_def";
val _ = emit "consume_kw_def_typed" "consume_kw_def";
val _ = emit "keep_kw_def_typed" "keep_kw_def";
val _ = emit "keep_ident_def_typed" "keep_ident_def";
val _ = emit "keep_annot_def_typed" "keep_annot_def";
val _ = emit "keep_ffi_ident_def_typed" "keep_ffi_ident_def";
val _ = emit "keep_int_def_typed" "keep_int_def";
val _ = emit "keep_nat_def_typed" "keep_nat_def";
val _ = emit "extract_sum_def_typed" "extract_sum_def";
val _ = emit "choicel_def_typed" "choicel_def";
val _ = emit "pegf_def_typed" "pegf_def";
val _ = emit "seql_def_typed" "seql_def";
val _ = emit "try_def_typed" "try_def";
val _ = emit "try_default_def_typed" "try_default_def";
val _ = emit "try_ProgNT_def_typed" "try_ProgNT_def";
val _ = emit "pancake_peg_def_typed" "pancake_peg_def";
val _ = emit "FDOM_pancake_peg_typed" "FDOM_pancake_peg";
val _ = emit "pancake_peg_applied_typed" "pancake_peg_applied";
val _ = emit "pancake_peg_applied_fun_typed" "pancake_peg_applied'";
val _ = emit "pancake_exec_thm_typed" "pancake_exec_thm";
val _ = emit "parse_statement_def_typed" "parse_statement_def";
val _ = emit "parse_def_typed" "parse_def";
val _ = emit "peg0_pegf_typed" "peg0_pegf";
val _ = emit "peg0_seql_typed" "peg0_seql";
val _ = emit "peg0_keep_tok_typed" "peg0_keep_tok";
val _ = emit "peg0_consume_tok_typed" "peg0_consume_tok";
val _ = emit "peg0_keep_kw_typed" "peg0_keep_kw";
val _ = emit "peg0_consume_kw_typed" "peg0_consume_kw";
val _ = emit "peg0_keep_int_typed" "peg0_keep_int";
val _ = emit "peg0_keep_nat_typed" "peg0_keep_nat";
val _ = emit "peg0_keep_ident_typed" "peg0_keep_ident";
val _ = emit "peg0_keep_ffi_ident_typed" "peg0_keep_ffi_ident";
val _ = emit "peg0_choicel_typed" "peg0_choicel";
val _ = emit "pancake_wfpeg_thm_typed" "pancake_wfpeg_thm";
val _ = emit "pancake_wfpeg_FunNT_thm_typed" "pancake_wfpeg_FunNT_thm";
val _ = emit "PEG_wellformed_typed" "PEG_wellformed";

(* Local panPEG statements replayed verbatim from the source. *)
val _ = show_term "frange_image_typed"
  (Parse.Term `FRANGE fm = IMAGE (FAPPLY fm) (FDOM fm)`);
val _ = show_term "subexprs_mknt_typed"
  (Parse.Term `subexprs (mknt n) = {mknt n}`);
