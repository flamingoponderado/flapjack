(* Typed captures for the pegComplete reviewed rows.

   `pegCompleteTheory` is not built in the probe build, so these statements are
   replayed with `Parse.Term` in the preamble/ast scope; none of them mentions a
   pegComplete constant (they are pair, list, proposition and location facts, and
   `astTheory` brings in `locationTheory`'s `locs`/`Locs`/`merge_locs`). *)
load "preamble";
load "astTheory";
open HolKernel Parse boolLib bossLib;
open preamble locationTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = show_term "ALL_FST_NEQ_typed"
  (Parse.Term `!(p :'a # 'b) (x :'a).
     (!(y :'b). p <> (x,y)) <=> (?x0 y. p = (x0,y) /\ x0 <> x)`);
val _ = show_term "FST_NEQ_typed"
  (Parse.Term `!(p :'a # 'b) (x :'a).
     FST p <> x <=> (?x0 y. p = (x0,y) /\ x0 <> x)`);
val _ = show_term "MAP_EQ_CONS_typed"
  (Parse.Term `!(f :'a -> 'b) (l :'a list) (h :'b) (t :'b list).
     MAP f l = h::t <=> (?h0 t0. l = h0::t0 /\ f h0 = h /\ MAP f t0 = t)`);
val _ = show_term "elim_disjineq_typed"
  (Parse.Term `!(p :bool) (x :'a) (y :'a). p \/ x <> y <=> (x = y ==> p)`);
val _ = show_term "FST_EQ_typed"
  (Parse.Term `!(p :'a # 'b) (x :'a). FST p = x <=> (?y :'b. p = (x,y))`);
val _ = show_term "FST_IN_typed"
  (Parse.Term `!(p :'a # 'b) (s :'a -> bool). FST p IN s <=>
     (?tk l. p = (tk,l) /\ tk IN s)`);
val _ = show_term "FST_NOTIN_typed"
  (Parse.Term `!(p :'a # 'b) (s :'a -> bool). FST p NOTIN s <=>
     (?tk l. p = (tk,l) /\ tk NOTIN s)`);
val _ = show_term "disjImpI_typed"
  (Parse.Term `!(p :bool) (q :bool). ~p \/ q <=> (p ==> q)`);
val _ = show_term "elim_det_typed"
  (Parse.Term `!(P :'a -> bool) (y :'a). (!x. P x <=> (x = y)) ==> P y`);
val _ = show_term "pmap_EQ_typed"
  (Parse.Term `!(x :'c) (y :'d) (f :'a -> 'c) (g :'b -> 'd) (p :'a # 'b).
     (x,y) = (f ## g) p <=> (?x0 y0. p = (x0,y0) /\ x = f x0 /\ y = g y0)`);
val _ = show_term "leftLoc_def_typed"
  (Parse.Term `!(l1 :locn) (l2 :locn). (leftLoc :locs -> locn) (Locs l1 l2) = l1`);
val _ = show_term "rightLoc_def_typed"
  (Parse.Term `!(l1 :locn) (l2 :locn). (rightLoc :locs -> locn) (Locs l1 l2) = l2`);
val _ = show_term "merge_locs_LR_typed"
  (Parse.Term `!(l1 :locs) (l2 :locs). merge_locs l1 l2 =
     Locs ((leftLoc :locs -> locn) l1) ((rightLoc :locs -> locn) l2)`);
val _ = show_term "leftLoc_merge_locs_typed"
  (Parse.Term `!(l1 :locs) (l2 :locs).
     (leftLoc :locs -> locn) (merge_locs l1 l2) = (leftLoc :locs -> locn) l1`);
val _ = show_term "rightLoc_merge_locs_typed"
  (Parse.Term `!(l1 :locs) (l2 :locs).
     (rightLoc :locs -> locn) (merge_locs l1 l2) = (rightLoc :locs -> locn) l2`);
val _ = show_term "list_case_lemma_typed"
  (Parse.Term `!(x :'a) (a :'a list) (f :'a -> 'a list -> 'a list).
     ([x] = (case a of [] => [] | h::t => f h t)) <=>
     (a <> [] /\ [x] = f (HD a) (TL a))`);
val _ = show_term "option_case_eq_typed"
  (Parse.Term `!(optv :'a option) (n :'b) (v :'b) (sf :'a -> 'b).
     (option_CASE optv n sf = v) <=>
     ((optv = NONE /\ n = v) \/ (?v0. optv = SOME v0 /\ sf v0 = v))`);
val _ = show_term "merge_list_locs_HDLAST_typed"
  (Parse.Term `!(t :locs list) (h :locs).
     merge_list_locs (h::t) = merge_locs h (LAST (h::t))`);
val _ = show_term "FLAT_EQ_CONS_typed"
  (Parse.Term `!(ll :'a list list) (h :'a) (t :'a list).
     FLAT ll = h::t <=>
     (?p t0 s. ll = p ++ [h::t0] ++ s /\ EVERY ((=) []) p /\ FLAT (t0::s) = t)`);

(* The parse-tree helper declarations themselves, read from the built
   `pegCompleteTheory` so the capture is the elaborated HOL statement. *)
load "pegCompleteTheory";

fun show label th =
  let val fvs = free_vars (concl th) in
    (print (label ^ "=");
     if null fvs then ()
     else (print "∀*";
           app (fn v =>
             let val ts = type_to_string (type_of v)
                 val ts = if String.sub (ts, 0) = #":"
                          then String.extract (ts, 1, NONE) else ts
             in print "("; print (#1 (dest_var v));
                print " :"; print ts; print ") " end) fvs;
           print ". ");
     app (fn h => (print_term h; print " ==> ")) (hyp th);
     print_term (concl th); print "\n")
  end;

fun emit label name =
  case DB.lookup {Thy = "pegComplete", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in pegComplete>\n");

val _ = emit "left_insert1_def_typed" "left_insert1_def";
val _ = emit "left_insert1_FOLDL_typed" "left_insert1_FOLDL";
val _ = emit "ptree_loc_mkNd_typed" "ptree_loc_mkNd";
val _ = emit "left_insert2_def_typed" "left_insert2_def";
val _ = emit "left_insert2_FOLDL_typed" "left_insert2_FOLDL";
val _ = emit "left_insert_def_typed" "left_insert_def";
val _ = emit "left_insert_mkNd_typed" "left_insert_mkNd";
val _ = emit "left_insert1_mkNd_typed" "left_insert1_mkNd";
val _ = emit "left_insert2_mkNd_typed" "left_insert2_mkNd";
val _ = emit "leftmost_def_typed" "leftmost_def";
val _ = emit "leftmost_mkNd_DType_typed" "leftmost_mkNd_DType";
val _ = emit "leftmost_mkNd_Tbase_typed" "leftmost_mkNd_Tbase";
val _ = emit "leftmost_FOLDL_typed" "leftmost_FOLDL";
val _ = emit "peg_eval_tok_CONS_NONE_typed" "peg_eval_tok_CONS_NONE";
val _ = emit "peg_eval_tok_typed" "peg_eval_tok";
val _ = emit "peg_eval_tok_NIL_typed" "peg_eval_tok_NIL";
val _ = emit "ptree_head_eq_tok_typed" "ptree_head_eq_tok";
val _ = emit "peg_eval_NT_typed" "peg_eval_NT";
val _ = emit "peg_eval_seqempty_typed" "peg_eval_seqempty";
val _ = emit "sym2peg_def_typed" "sym2peg_def";
val _ = emit "choicel_cons_typed" "choicel_cons";
val _ = emit "choicel_cons_NONE_typed" "choicel_cons_NONE";
val _ = emit "seql_cons_typed" "seql_cons";
val _ = emit "seql_cons_SOME_typed" "seql_cons_SOME";
val _ = emit "peg_seql_NONE_det_typed" "peg_seql_NONE_det";
val _ = emit "peg_eval_tokSymP_NONE_typed" "peg_eval_tokSymP_NONE";
val _ = emit "nestoppers_def_typed" "nestoppers_def";
val _ = emit "stoppers_def_typed" "stoppers_def";
val _ = emit "nUQConstructorName_input_monotone_typed" "nUQConstructorName_input_monotone";
val _ = emit "peg_eval_NT_NONE_typed" "peg_eval_NT_NONE";
val _ = emit "nUQTyOp_input_monotone_typed" "nUQTyOp_input_monotone";
val _ = emit "nTyOp_input_monotone_typed" "nTyOp_input_monotone";
val _ = emit "nUQTyOp_input_monotone_prime_typed" "nUQTyOp_input_monotone'";
val _ = emit "nTyOp_input_monotone_prime_typed" "nTyOp_input_monotone'";
val _ = emit "nConstructorName_input_monotone_typed" "nConstructorName_input_monotone";
val _ = emit "nConstructorName_NONE_input_monotone_typed" "nConstructorName_NONE_input_monotone";
val _ = emit "nV_input_monotone_typed" "nV_input_monotone";
val _ = emit "nV_NONE_input_monotone_typed" "nV_NONE_input_monotone";
val _ = emit "nOpID_input_monotone_typed" "nOpID_input_monotone";
val _ = emit "rfirstSet_nonempty_fringe_typed" "rfirstSet_nonempty_fringe";
val _ = emit "peg_eval_NIL_NT_typed" "peg_eval_NIL_NT";
val _ = emit "not_nullable_input_CONS_typed" "not_nullable_input_CONS";
val _ = emit "not_nullable_seql_input_CONS_typed" "not_nullable_seql_input_CONS";
val _ = emit "not_peg0_peg_eval_NIL_NONE_typed" "not_peg0_peg_eval_NIL_NONE";
val _ = show_term "ptree_head_eq_tok0_typed"
  (Parse.Term `!(tk :'a) (pt :('a, 'b, 'c) parsetree).
     (ptree_head pt = (TOK (tk:'a) :('a,'b) symbol)) <=>
     (?l :'c. pt = Lf ((TOK tk :('a,'b) symbol), l))`);
val _ = emit "ptree_loc_left_insert1_typed" "ptree_loc_left_insert1";
val _ = emit "ptree_loc_left_insert2_typed" "ptree_loc_left_insert2";
val _ = emit "ptree_loc_left_insert_typed" "ptree_loc_left_insert";
val _ = emit "left_insert_mk_linfix_typed" "left_insert_mk_linfix";
val _ = emit "ptPapply0_FOLDL_typed" "ptPapply0_FOLDL";
(* `cmlPEG_total` is an SML-level `val` derivation in pegCompleteScript, so it
   is not in the theory database; replay its typed statement instead. *)
val _ = show_term "cmlPEG_total_typed"
  (Parse.Term `∀(s :(token # locs) list)
     (e :(token, MMLnonT, (token, MMLnonT, locs) parsetree list, string) pegsym).
     e ∈ Gexprs cmlPEG ⇒
     ∃(r :((token # locs) list, (token, MMLnonT, locs) parsetree list, string) pegresult).
       peg_eval cmlPEG (s,e) r`);
val _ = emit "peg_respects_firstSets_typed" "peg_respects_firstSets";
val _ = emit "firstSet_respect_peg_eval_not_success_typed" "firstSet_respect_peg_eval_not_success";
val _ = emit "eOR_wrongtok_typed" "eOR_wrongtok";
val _ = emit "peg_respects_firstSets_prime_typed" "peg_respects_firstSets'";
val _ = emit "nTyOplist_input_monotone_typed" "nTyOplist_input_monotone";
val _ = emit "eapp_reassociated_typed" "eapp_reassociated";
val _ = emit "dtype_reassociated_typed" "dtype_reassociated";
val _ = emit "lassoc_reassociated_typed" "lassoc_reassociated";
