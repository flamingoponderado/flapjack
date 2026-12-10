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
