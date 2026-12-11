(* Typed source declarations for cmlNTPropsScript (task 273): the first sets of
   the cmlG nonterminals that the parser proofs build on. *)
load "cmlNTPropsTheory";
open HolKernel Parse boolLib bossLib;
open cmlNTPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "firstSet_nTypeDec_typed" "cmlNTProps" "firstSet_nTypeDec";
val _ = emitIn "firstSet_nTypeAbbrevDec_typed" "cmlNTProps" "firstSet_nTypeAbbrevDec";
val _ = emitIn "firstSet_nStructure_typed" "cmlNTProps" "firstSet_nStructure";
val _ = emitIn "firstSet_nLetDec_typed" "cmlNTProps" "firstSet_nLetDec";
val _ = emitIn "firstSet_nDecl_typed" "cmlNTProps" "firstSet_nDecl";
val _ = emitIn "firstSet_nUQTyOp_typed" "cmlNTProps" "firstSet_nUQTyOp";
val _ = emitIn "firstSet_nTyOp_typed" "cmlNTProps" "firstSet_nTyOp";
val _ = emitIn "firstSet_nLetDecs_typed" "cmlNTProps" "firstSet_nLetDecs";
val _ = emitIn "firstSet_nSpecLine_typed" "cmlNTProps" "firstSet_nSpecLine";
val _ = emitIn "firstSet_nSpecLineList_typed" "cmlNTProps" "firstSet_nSpecLineList";
val _ = emitIn "firstSet_nCompOps_typed" "cmlNTProps" "firstSet_nCompOps";
val _ = emitIn "firstSet_nMultOps_typed" "cmlNTProps" "firstSet_nMultOps";
val _ = emitIn "firstSet_nRelOps_typed" "cmlNTProps" "firstSet_nRelOps";
val _ = emitIn "firstSet_nAddOps_typed" "cmlNTProps" "firstSet_nAddOps";
val _ = emitIn "firstSet_nListOps_typed" "cmlNTProps" "firstSet_nListOps";
val _ = emitIn "firstSet_nEtuple_typed" "cmlNTProps" "firstSet_nEtuple";
val _ = emitIn "firstSet_nEliteral_typed" "cmlNTProps" "firstSet_nEliteral";
val _ = emitIn "firstSet_nUQConstructorName_typed" "cmlNTProps" "firstSet_nUQConstructorName";
val _ = emitIn "firstSet_nV_typed" "cmlNTProps" "firstSet_nV";
val _ = emitIn "firstSet_nConstructorName_typed" "cmlNTProps" "firstSet_nConstructorName";
val _ = emitIn "firstSet_nFQV_typed" "cmlNTProps" "firstSet_nFQV";
val _ = emitIn "firstSet_nEbase_typed" "cmlNTProps" "firstSet_nEbase";
val _ = emitIn "firstSet_nEapp_typed" "cmlNTProps" "firstSet_nEapp";
val _ = emitIn "firstSet_nEmult_typed" "cmlNTProps" "firstSet_nEmult";
val _ = emitIn "firstSet_nEadd_typed" "cmlNTProps" "firstSet_nEadd";
val _ = emitIn "firstSet_nElistop_typed" "cmlNTProps" "firstSet_nElistop";
val _ = emitIn "firstSet_nErel_typed" "cmlNTProps" "firstSet_nErel";
val _ = emitIn "firstSet_nEcomp_typed" "cmlNTProps" "firstSet_nEcomp";
val _ = emitIn "firstSet_nEbefore_typed" "cmlNTProps" "firstSet_nEbefore";
val _ = emitIn "firstSet_nEtyped_typed" "cmlNTProps" "firstSet_nEtyped";
val _ = emitIn "firstSet_nElogicAND_typed" "cmlNTProps" "firstSet_nElogicAND";
val _ = emitIn "firstSet_nElogicOR_typed" "cmlNTProps" "firstSet_nElogicOR";
val _ = emitIn "firstSet_nEhandle_typed" "cmlNTProps" "firstSet_nEhandle";
val _ = emitIn "firstSet_nE_typed" "cmlNTProps" "firstSet_nE";
val _ = emitIn "firstSet_nEseq_typed" "cmlNTProps" "firstSet_nEseq";
val _ = emitIn "firstSet_nElist1_typed" "cmlNTProps" "firstSet_nElist1";
val _ = emitIn "firstSet_nElist2_typed" "cmlNTProps" "firstSet_nElist2";
val _ = emitIn "firstSet_nPtuple_typed" "cmlNTProps" "firstSet_nPtuple";
val _ = emitIn "firstSet_nPbase_typed" "cmlNTProps" "firstSet_nPbase";
val _ = emitIn "NOTIN_firstSet_nE_typed" "cmlNTProps" "NOTIN_firstSet_nE";
val _ = emitIn "firstSet_nPTbase_typed" "cmlNTProps" "firstSet_nPTbase";
val _ = emitIn "firstSet_nTbaseList_typed" "cmlNTProps" "firstSet_nTbaseList";
val _ = emitIn "firstSet_nTyVarList_typed" "cmlNTProps" "firstSet_nTyVarList";
val _ = emitIn "firstSet_nPConApp_typed" "cmlNTProps" "firstSet_nPConApp";
val _ = emitIn "firstSet_nPapp_typed" "cmlNTProps" "firstSet_nPapp";
val _ = emitIn "firstSet_nPcons_typed" "cmlNTProps" "firstSet_nPcons";
val _ = emitIn "firstSet_nPas_typed" "cmlNTProps" "firstSet_nPas";
val _ = emitIn "firstSet_nPattern_typed" "cmlNTProps" "firstSet_nPattern";
val _ = emitIn "firstSet_nPatternList_typed" "cmlNTProps" "firstSet_nPatternList";
val _ = emitIn "firstSet_nPbaseList1_typed" "cmlNTProps" "firstSet_nPbaseList1";
val _ = emitIn "firstSet_nPEsfx_typed" "cmlNTProps" "firstSet_nPEsfx";
val _ = emitIn "firstSet_nDecls_typed" "cmlNTProps" "firstSet_nDecls";
val _ = emitIn "firstSet_nNonETopLevelDecs_typed" "cmlNTProps" "firstSet_nNonETopLevelDecs";
val _ = emitIn "firstSet_nTopLevelDecs_typed" "cmlNTProps" "firstSet_nTopLevelDecs";
val _ = emitIn "NOTIN_firstSet_nV_typed" "cmlNTProps" "NOTIN_firstSet_nV";
val _ = emitIn "NOTIN_firstSet_nFQV_typed" "cmlNTProps" "NOTIN_firstSet_nFQV";
val _ = emitIn "NOTIN_firstSet_nConstructorName_typed" "cmlNTProps" "NOTIN_firstSet_nConstructorName";
val _ = emitIn "firstSets_nV_nConstructorName_typed" "cmlNTProps" "firstSets_nV_nConstructorName";
