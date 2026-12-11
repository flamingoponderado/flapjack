(* Typed source declarations for NTpropertiesScript (task 273): the `firstSet`
   definition, which pegComplete's `nestoppers`/`stoppers` build on. *)
load "NTpropertiesTheory";
open HolKernel Parse boolLib bossLib;
open NTpropertiesTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emitIn label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emitIn "firstSet_def_typed" "NTproperties" "firstSet_def";
val _ = emitIn "firstSet_nonempty_fringe_typed" "NTproperties" "firstSet_nonempty_fringe";
val _ = emitIn "IN_firstSet_typed" "NTproperties" "IN_firstSet";
val _ = emitIn "nullable_def_typed" "NTproperties" "nullable_def";

val _ = emitIn "derives_TOK_typed" "NTproperties" "derives_TOK";
val _ = emitIn "nullable_NIL_typed" "NTproperties" "nullable_NIL";
val _ = emitIn "nullable_CONS_TOK_typed" "NTproperties" "nullable_CONS_TOK";
val _ = emitIn "nullable_CONS_NT_typed" "NTproperties" "nullable_CONS_NT";
val _ = emitIn "firstSet_NIL_typed" "NTproperties" "firstSet_NIL";
val _ = emitIn "derives_preserves_leading_toks_typed" "NTproperties" "derives_preserves_leading_toks";
val _ = emitIn "firstSet_TOK_typed" "NTproperties" "firstSet_TOK";
val _ = emitIn "firstSet_NT_typed" "NTproperties" "firstSet_NT";
val _ = emitIn "nullable_by_singletons_typed" "NTproperties" "nullable_by_singletons";
val _ = emitIn "firstSet_CONS_I_typed" "NTproperties" "firstSet_CONS_I";
val _ = emitIn "firstSet_singleton_typed" "NTproperties" "firstSet_singleton";
val _ = emitIn "nts_derive_def_typed" "NTproperties" "nts_derive_def";
val _ = emitIn "firstSetML_def_typed" "NTproperties" "firstSetML_def";
val _ = emitIn "firstSetML_firstSet_typed" "NTproperties" "firstSetML_firstSet";
val _ = emitIn "firstSetML_nullable_prefix_typed" "NTproperties" "firstSetML_nullable_prefix";
val _ = emitIn "firstSetML_CONS_I_typed" "NTproperties" "firstSetML_CONS_I";
val _ = emitIn "distinct_nts_derive_firstSetML_typed" "NTproperties" "distinct_nts_derive_firstSetML";
val _ = emitIn "nts_derive_APPEND_E_typed" "NTproperties" "nts_derive_APPEND_E";
val _ = emitIn "nullable_alltrees_typed" "NTproperties" "nullable_alltrees";
val _ = emitIn "firstSet_nts_derive_typed" "NTproperties" "firstSet_nts_derive";
val _ = emitIn "firstSet_firstSetML_typed" "NTproperties" "firstSet_firstSetML";
val _ = emitIn "firstSetML_eqn_typed" "NTproperties" "firstSetML_eqn";
