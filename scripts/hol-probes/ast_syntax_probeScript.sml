load "astTheory";
load "source_to_flatTheory";
open HolKernel Parse boolLib bossLib astTheory;
val _ = Globals.linewidth := 1000000;
val _ = (print "ast_t_datatype_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (TypeBase.case_def_of ``:ast$ast_t``)); print "\n");
val _ = (print "pat_datatype_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (TypeBase.case_def_of ``:ast$pat``)); print "\n");
val _ = (print "exp_datatype_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (TypeBase.case_def_of ``:ast$exp``)); print "\n");
val _ = (print "dec_datatype_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (TypeBase.case_def_of ``:ast$dec``)); print "\n");
val _ = (print "type_def_abbrev="; print (type_to_string ``:type_def``); print "\n");
val _ = if null (hyp (pat_bindings_def)) then () else raise Fail "hypotheses: pat_bindings_def";
val _ = (print "pat_bindings_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (pat_bindings_def)); print "\n");
val _ = (print "pat_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "ast" "pat_size_def")); print "\n");
val _ = (print "ast_t_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "ast" "ast_t_size_def")); print "\n");
val _ = (print "id_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "namespace" "id_size_def")); print "\n");
val _ = (print "ast_pat1_size_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "source_to_flat" "ast_pat1_size")); print "\n");
val _ = (print "exp_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "ast" "exp_size_def")); print "\n");
val _ = (print "dec_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "ast" "dec_size_def")); print "\n");
val _ = (print "lop_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "ast" "lop_size_def")); print "\n");
val _ = (print "locs_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "location" "locs_size_def")); print "\n");
val _ = (print "locn_size_def_typed="; Lib.with_flag (Globals.show_types,true) print_term (concl (DB.fetch "location" "locn_size_def")); print "\n");
fun show_eval label tm =
  (print (label ^ "="); print_term (concl (EVAL tm)); print "\n");
val _ = show_eval "exp_size_lit_typed" ``ast$exp_size (ast$Lit (IntLit 3))``;
val _ = show_eval "exp_size_let_typed" ``ast$exp_size (ast$Let (SOME (strlit "x")) (ast$Lit (IntLit 3)) (ast$Var (Short (strlit "y"))))``;
val _ = show_eval "exp_size_con2_typed" ``ast$exp_size (ast$Con NONE [ast$Lit (IntLit 1); ast$Lit (IntLit 2)])``;
val _ = show_eval "dec_size_dlet_typed" ``ast$dec_size (ast$Dlet unknown_loc Pany (ast$Lit (IntLit 3)))``;
val _ = show_eval "exp_size_force_char_typed" ``ast$exp_size (ast$App (ast$ThunkOp ast$ForceThunk) [ast$Lit (ast$Char #"a")])``;

