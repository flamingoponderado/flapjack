(* Typed captures for the `cmlPEGScript.sml` grammar-building helpers ported in
   `Flapjack/CakeParser/PegCml.lean`.  `cmlPEGTheory` is built in the CakeML
   probe installation; each definition's exported equation theorem is emitted
   with its types. *)
load "cmlPEGTheory";
open HolKernel Parse boolLib bossLib;

open cmlPEGTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "sumID_def_typed" cmlPEGTheory.sumID_def;
val _ = emit "mktokLf_def_typed" cmlPEGTheory.mktokLf_def;
val _ = emit "mkNd_def_typed" cmlPEGTheory.mkNd_def;
val _ = emit "bindNT0_def_typed" cmlPEGTheory.bindNT0_def;
val _ = emit "bindNT_def_typed" cmlPEGTheory.bindNT_def;
val _ = emit "mk_linfix_def_typed" cmlPEGTheory.mk_linfix_def;
val _ = emit "mk_rinfix_def_typed" cmlPEGTheory.mk_rinfix_def;
val _ = emit "peg_linfix_def_typed" cmlPEGTheory.peg_linfix_def;
val _ = emit "choicel_def_typed_cml" cmlPEGTheory.choicel_def;
val _ = emit "pegf_def_typed_cml" cmlPEGTheory.pegf_def;
val _ = emit "seql_def_typed" cmlPEGTheory.seql_def;
val _ = emit "try_def_typed" cmlPEGTheory.try_def;
val _ = emit "tokeq_def_typed" cmlPEGTheory.tokeq_def;
val _ = emit "tokSymP_def_typed" cmlPEGTheory.tokSymP_def;
val _ = emit "pnt_def_typed" cmlPEGTheory.pnt_def;
val _ = emit "peg_UQConstructorName_def_typed" cmlPEGTheory.peg_UQConstructorName_def;
val _ = emit "peg_TypeDec_def_typed" cmlPEGTheory.peg_TypeDec_def;
val _ = emit "peg_V_def_typed" cmlPEGTheory.peg_V_def;
val _ = emit "peg_longV_def_typed" cmlPEGTheory.peg_longV_def;
val _ = emit "peg_EbaseParenFn_def_typed" cmlPEGTheory.peg_EbaseParenFn_def;
val _ = emit "peg_EbaseParen_def_typed" cmlPEGTheory.peg_EbaseParen_def;
val _ = emit "peg_StructName_def_typed" cmlPEGTheory.peg_StructName_def;
val _ = emit "ptPapply0_def_typed" cmlPEGTheory.ptPapply0_def;
val _ = emit "ptPapply_def_typed" cmlPEGTheory.ptPapply_def;
val _ = emit "cmlPEG_def_typed" cmlPEGTheory.cmlPEG_def;
val _ = emit "peg0_pegf_typed" cmlPEGTheory.peg0_pegf;
val _ = emit "peg0_seql_typed" cmlPEGTheory.peg0_seql;
val _ = emit "peg0_tokeq_typed" cmlPEGTheory.peg0_tokeq;
val _ = emit "peg0_tokSymP_typed" cmlPEGTheory.peg0_tokSymP;
val _ = emit "peg0_choicel_typed" cmlPEGTheory.peg0_choicel;
val _ = emit "FDOM_cmlPEG_typed" cmlPEGTheory.FDOM_cmlPEG;
val _ = emit "FDOM_cmlPEG_nts_typed" cmlPEGTheory.FDOM_cmlPEG_nts;
val _ = emit "NTS_in_PEG_exprs_typed" cmlPEGTheory.NTS_in_PEG_exprs;
val _ = emit "PEG_wellformed_typed" cmlPEGTheory.PEG_wellformed;
val _ = emit "cml_wfpeg_thm_typed" cmlPEGTheory.cml_wfpeg_thm;
val _ = emit "parse_TopLevelDecs_total_typed" cmlPEGTheory.parse_TopLevelDecs_total;
val _ = emit "cmlG_def_typed" (DB.fetch "gram" "cmlG_def");
val _ = emit "Ndl_def_typed" (DB.fetch "gram" "Ndl_def");
val _ = emit "Lfl_def_typed" (DB.fetch "gram" "Lfl_def");
val _ = emit "coreloop_TopLevelDecs_total_typed" cmlPEGTheory.coreloop_TopLevelDecs_total;
val _ = emit "owhile_TopLevelDecs_total_typed" cmlPEGTheory.owhile_TopLevelDecs_total;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");
val _ = show_term "frange_image_typed"
  (Parse.Term `FRANGE (fm :'a |-> 'b) = IMAGE (FAPPLY fm) (FDOM fm)`);
val _ = show_term "subexprs_pnt_typed"
  (Parse.Term `subexprs (pnt (n :MMLnonT)) = {pnt n}`);
