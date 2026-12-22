(* Typed captures for the HOL itreeScript declarations the itree_semantics
   port needs: the Div-carrying path carrier's constructor laws, case laws and
   itree_unfold_err.  The rep-level definitions are deleted from the theory
   export, so they are replayed from the pinned source text with show_types
   on. *)
load "preamble";
load "itreeTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open itreeTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun replay label text =
  (print (label ^ "=");
   print_term (Parse.Term [QUOTE text]); print "\n");

val repc = Term.prim_mk_const {Thy = "itree", Name = "itree_rep"};
val absc = Term.prim_mk_const {Thy = "itree", Name = "itree_abs"};
val retrepc = Term.prim_mk_const {Thy = "itree", Name = "Ret_rep"};
val divrepc = Term.prim_mk_const {Thy = "itree", Name = "Div_rep"};
val visrepc = Term.prim_mk_const {Thy = "itree", Name = "Vis_rep"};
val retc = Term.prim_mk_const {Thy = "itree", Name = "Ret"};
val divc = Term.prim_mk_const {Thy = "itree", Name = "Div"};
val visc = Term.prim_mk_const {Thy = "itree", Name = "Vis"};
val pathokc = Term.prim_mk_const {Thy = "itree", Name = "path_ok"};
val repokc = Term.prim_mk_const {Thy = "itree", Name = "itree_rep_ok"};
val unfpathc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold_path"};
val unfc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold"};
val unflowerrcpathc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold_err_path"};
val unflowerrc = Term.prim_mk_const {Thy = "itree", Name = "itree_unfold_err"};
val itreecasec = Term.prim_mk_const {Thy = "itree", Name = "itree_CASE"};
val _ = List.app Parse.overload_on
  [("itree_rep", repc), ("itree_abs", absc), ("Ret_rep", retrepc),
   ("Div_rep", divrepc), ("Vis_rep", visrepc), ("Ret", retc),
   ("Div", divc), ("Vis", visc), ("path_ok", pathokc),
   ("itree_rep_ok", repokc), ("itree_unfold_path", unfpathc),
   ("itree_unfold", unfc),
   ("itree_unfold_err_path", unflowerrcpathc),
   ("itree_unfold_err", unflowerrc), ("itree_CASE", itreecasec)];

val _ = replay "path_ok_def_typed"
  "!(path :'a list) (f :'a list -> ('e,'r) itree_el). \
   \ path_ok path f <=> \
   \ !(xs :'a list) (y :'a) (ys :'a list). \
   \   path = xs ++ y::ys ==> f xs <> Stuck /\\ !(z :'r). f xs <> Return z";

val _ = replay "itree_rep_ok_def_typed"
  "!(f :'a list -> ('e,'r) itree_el). \
   \ itree_rep_ok f <=> \
   \ !(path :'a list). ~path_ok path f ==> f path = Return (ARB :'r)";

val _ = replay "Ret_rep_def_typed"
  "!(x :'r). Ret_rep x = \
   \ \(path :'a list). if path = [] then Return x else Return (ARB :'r)";

val _ = replay "Div_rep_def_typed"
  "Div_rep = \
   \ \(path :'a list). if path = [] then Stuck else Return (ARB :'r)";

val _ = replay "Vis_rep_def_typed"
  "!(e :'e) (g :'a -> 'a list -> ('e,'r) itree_el). \
   \ Vis_rep e g = \
   \ \(path :'a list). case path of [] => Event e | (a::rest) => g a rest";

val _ = replay "Ret_def_typed" "!(x :'r). Ret x = itree_abs (Ret_rep x)";
val _ = replay "Div_def_typed" "Div = itree_abs Div_rep";
val _ = replay "Vis_def_typed"
  "!(e :'e) (g :'a -> ('a,'e,'r) itree). \
   \ Vis e g = itree_abs (Vis_rep e (itree_rep o g))";

val _ = replay "itree_unfold_path_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) (seed :'seed) \
   \ (rest :'a list) (n :'a). \
   \ (itree_unfold_path f seed ([] :'a list) = \
   \   case f seed of Ret' r => (Return r : ('e,'r) itree_el) | Div' => Stuck \
   \     | Vis' e g => Event e) /\\ \
   \ (itree_unfold_path f seed (n::rest) = \
   \   case f seed of \
   \     Ret' r => Return (ARB :'r) | Div' => Return (ARB :'r) \
   \   | Vis' e g => itree_unfold_path f (g n) rest)";

val _ = replay "itree_unfold_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) (seed :'seed). \
   \ itree_unfold f seed = itree_abs (itree_unfold_path f seed)";

val _ = replay "itree_unfold_err_path_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) \
   \ (rel :'e -> 'a -> bool) (err_f :'e -> 'a -> 'r) (err :'e -> 'r) \
   \ (seed :'seed) (rest :('a + 'a) list) (n :'a + 'a). \
   \ (itree_unfold_err_path f (rel,err_f,err) seed ([] :('a + 'a) list) = \
   \   case f seed of Ret' r => (Return r : ('e,'r) itree_el) | Div' => Stuck \
   \     | Vis' e g => Event e) /\\ \
   \ (itree_unfold_err_path f (rel,err_f,err) seed (n::rest) = \
   \   case f seed of \
   \     Ret' r => Return (ARB :'r) | Div' => Return (ARB :'r) \
   \   | Vis' e g => \
   \       case n of \
   \         INL x => (if rest = [] then Return (err_f e x) \
   \                    else Return (ARB :'r)) \
   \       | INR y => \
   \           (if rel e y then \
   \              itree_unfold_err_path f (rel,err_f,err) (g y) rest \
   \            else if rest = [] then Return (err e) \
   \            else Return (ARB :'r)))";

val _ = replay "itree_unfold_err_def_typed"
  "!(f :'seed -> ('a,'e,'r,'seed) itree_next) \
   \ (rel :'e -> 'a -> bool) (err_f :'e -> 'a -> 'r) (err :'e -> 'r) \
   \ (seed :'seed). \
   \ itree_unfold_err f (rel,err_f,err) seed = \
   \   itree_abs (itree_unfold_err_path f (rel,err_f,err) seed)";

val _ = replay "itree_CASE_def_typed"
  "!(t :('a,'e,'r) itree) ret div vis. \
   \ itree_CASE t ret div vis = \
   \   case itree_rep t [] of \
   \     Return r => ret r \
   \   | Stuck => div \
   \   | Event e => vis e (\(a :'a). itree_abs (\path. itree_rep t (a::path)))";

val _ = emit "Ret_11_typed" itreeTheory.Ret_11;
val _ = emit "Vis_11_typed" itreeTheory.Vis_11;
val _ = emit "itree_11_typed" itreeTheory.itree_11;
val _ = emit "itree_distinct_typed" itreeTheory.itree_distinct;
val _ = emit "itree_cases_typed" itreeTheory.itree_cases;
val _ = emit "itree_CASE_typed" itreeTheory.itree_CASE;
val _ = emit "itree_CASE_eq_typed" itreeTheory.itree_CASE_eq;
val _ = emit "itree_unfold_typed" itreeTheory.itree_unfold;
val _ = emit "itree_unfold_err_typed" itreeTheory.itree_unfold_err;

fun emitDatatype label ty =
  let
    val cs = TypeBase.constructors_of ty
    val parts = List.map (fn c =>
      let val (n, t) = dest_const c
      in n ^ ":" ^ type_to_string t end) cs
  in
    print (label ^ "=");
    print (String.concatWith "; " parts);
    print "\n"
  end;

val _ = emitDatatype "itree_el_typed" ``:('e,'r) itree$itree_el``;
val _ = emitDatatype "itree_next_typed" ``:('a,'e,'r,'seed) itree$itree_next``;

val _ = replay "itree_el_def_original_typed"
  "!(t :('a,'e,'r) itree) (a :'a) (ns :'a list). \
   \ (itree_el t ([] :'a list) = \
   \   itree_CASE t (\\r. Return r) Stuck (\\e g. Event e)) /\\ \
   \ (itree_el t (a::ns) = \
   \   itree_CASE t (\\r. Return (ARB :'r)) (Return (ARB :'r)) \
   \     (\\e g. itree_el (g a) ns))";

val _ = emit "itree_CASE_elim_typed" itreeTheory.itree_CASE_elim;
val _ = emit "itree_el_def_typed" itreeTheory.itree_el_def;
val _ = emit "itree_el_eqv_typed" itreeTheory.itree_el_eqv;
val _ = emit "itree_bisimulation_typed" itreeTheory.itree_bisimulation;
val _ = emit "itree_CASE_cong_typed" itreeTheory.itree_CASE_cong;
val _ = emit "datatype_itree_typed" itreeTheory.datatype_itree;

val _ = emit "iflat_def_typed" itreeTheory.iflat_def;
val _ = emit "iflat_div_typed" itreeTheory.iflat_div;
val _ = emit "iflat_ret_typed" itreeTheory.iflat_ret;
val _ = emit "iflat_vis_typed" itreeTheory.iflat_vis;
val _ = emit "iflat_eq_ret_typed" itreeTheory.iflat_eq_ret;
val _ = emit "iflat_eq_vis_typed" itreeTheory.iflat_eq_vis;
val _ = emit "iflat_eq_div_typed" itreeTheory.iflat_eq_div;

val _ = emit "imap_def_typed" itreeTheory.imap_def;
val _ = emit "imap_ret_typed" itreeTheory.imap_ret;
val _ = emit "imap_div_typed" itreeTheory.imap_div;
val _ = emit "imap_vis_typed" itreeTheory.imap_vis;
val _ = emit "imap_eq_ret_typed" itreeTheory.imap_eq_ret;
val _ = emit "imap_eq_vis_typed" itreeTheory.imap_eq_vis;
val _ = emit "imap_eq_div_typed" itreeTheory.imap_eq_div;
val _ = emit "imap_id_typed" itreeTheory.imap_id;
val _ = emit "imap_composition_typed" itreeTheory.imap_composition;

val _ = emit "ibind_def_typed" itreeTheory.ibind_def;
val _ = emit "ibind_left_id_typed" itreeTheory.ibind_left_id;
val _ = emit "ibind_right_id_typed" itreeTheory.ibind_right_id;
val _ = emit "ibind_eq_ret_typed" itreeTheory.ibind_eq_ret;
val _ = emit "ibind_eq_div_typed" itreeTheory.ibind_eq_div;
val _ = emit "ibind_eq_vis_typed" itreeTheory.ibind_eq_vis;
val _ = emit "ibind_assoc_typed" itreeTheory.ibind_assoc;

val _ = emit "iset_rules_typed" itreeTheory.iset_rules;
val _ = emit "iset_ind_typed" itreeTheory.iset_ind;
val _ = emit "iset_cases_typed" itreeTheory.iset_cases;
val _ = emit "iset_thm_typed" itreeTheory.iset_thm;

val _ = emit "ifinite_rules_typed" itreeTheory.ifinite_rules;
val _ = emit "ifinite_ind_typed" itreeTheory.ifinite_ind;
val _ = emit "ifinite_cases_typed" itreeTheory.ifinite_cases;

val _ = emit "itruncate_def_typed" itreeTheory.itruncate_def;
val _ = emit "itruncate_ret_typed" itreeTheory.itruncate_ret;
val _ = emit "itruncate_implies_ifinite_typed" itreeTheory.itruncate_implies_ifinite;
val _ = emit "iset_truncate_typed" itreeTheory.iset_truncate;
val _ = emit "iset_flat_1_typed" itreeTheory.iset_flat_1;
val _ = emit "iset_flat_2_typed" itreeTheory.iset_flat_2;
val _ = emit "iset_flat_typed" itreeTheory.iset_flat;
val _ = emit "iset_map_1_typed" itreeTheory.iset_map_1;
val _ = emit "iset_map_2_typed" itreeTheory.iset_map_2;
val _ = emit "iset_map_typed" itreeTheory.iset_map;

val _ = emit "at_path_rules_typed" itreeTheory.at_path_rules;
val _ = emit "at_path_ind_typed" itreeTheory.at_path_ind;
val _ = emit "at_path_cases_typed" itreeTheory.at_path_cases;
val _ = emit "at_path_thm_typed" itreeTheory.at_path_thm;
val _ = emit "at_path_implies_iset_typed" itreeTheory.at_path_implies_iset;
val _ = emit "iset_iff_exists_path_typed" itreeTheory.iset_iff_exists_path;

val _ = emit "ievery_rules_typed" itreeTheory.ievery_rules;
val _ = emit "ievery_coind_typed" itreeTheory.ievery_coind;
val _ = emit "ievery_cases_typed" itreeTheory.ievery_cases;
val _ = emit "ievery_thm_typed" itreeTheory.ievery_thm;
val _ = emit "iexists_rules_typed" itreeTheory.iexists_rules;
val _ = emit "iexists_ind_typed" itreeTheory.iexists_ind;
val _ = emit "iexists_cases_typed" itreeTheory.iexists_cases;
val _ = emit "iexists_thm_typed" itreeTheory.iexists_thm;
val _ = emit "not_ievery_exists_typed" itreeTheory.not_ievery_exists;
val _ = emit "ievery_set_typed" itreeTheory.ievery_set;
val _ = emit "iexists_set_typed" itreeTheory.iexists_set;

fun showTerm label tm = (print (label ^ "="); print_term tm; print "\n");

(* Local rep-level declarations are not exported to the theory DB; replay
   their source statements with show_types on. *)
val _ = showTerm "type_inhabited_typed"
  ``?(f :'a list -> ('e,'r) itree_el). itree_rep_ok f``;
val _ = showTerm "itree_rep_ok_itree_rep_typed"
  ``!(t :('a,'e,'r) itree). itree_rep_ok (itree_rep t)``;
val _ = showTerm "itree_abs_11_typed"
  ``itree_rep_ok (r1 :'a list -> ('e,'r) itree_el) /\
     itree_rep_ok (r2 :'a list -> ('e,'r) itree_el) ==>
     (itree_abs r1 = itree_abs r2 <=> r1 = r2)``;
val _ = showTerm "itree_rep_11_typed"
  ``(itree_rep (t1 :('a,'e,'r) itree) = itree_rep (t2 :('a,'e,'r) itree)) =
     (t1 = t2)``;
val _ = showTerm "itree_rep_ok_Ret_typed"
  ``!(x :'r). itree_rep_ok (Ret_rep x : 'a list -> ('e,'r) itree_el)``;
val _ = showTerm "itree_rep_ok_Div_typed"
  ``itree_rep_ok (Div_rep : 'a list -> ('e,'r) itree_el)``;
val _ = showTerm "itree_rep_ok_Vis_typed"
  ``!(a :'a) (g :'a -> 'a list -> ('e,'r) itree_el).
     (!(a :'a). itree_rep_ok (g a)) ==>
     itree_rep_ok (Vis_rep (e :'e) g)``;
val _ = showTerm "Ret_rep_11_typed"
  ``!(x :'r) (y :'r). Ret_rep x = Ret_rep y <=> x = y``;
val _ = showTerm "Vis_rep_11_typed"
  ``!(x :'e) (y :'e)
     (g :'a -> 'a list -> ('e,'r) itree_el)
     (g' :'a -> 'a list -> ('e,'r) itree_el).
     Vis_rep x g = Vis_rep y g' <=> x = y /\ g = g'``;
val _ = showTerm "itree_all_distinct_typed"
  ``!(x :'r) (e :'e) (g :'a -> ('a,'e,'r) itree).
     ALL_DISTINCT [Ret x; Div; Vis e g :('a,'e,'r) itree]``;
val _ = showTerm "rep_exists_typed"
  ``itree_rep_ok (f :'a list -> ('e,'r) itree_el) ==>
     (? (x :'r). f = Ret_rep x) \/
     (f = Div_rep) \/
     ? (a :'e) (g :'a -> 'a list -> ('e,'r) itree_el).
       f = Vis_rep a g /\ ! (v :'a). itree_rep_ok (g v)``;
val _ = showTerm "itree_rep_abs_itree_unfold_path_typed"
  ``itree_rep (itree_abs (itree_unfold_path
     (f :'seed -> ('a,'e,'r,'seed) itree_next) (s :'seed))) =
     itree_unfold_path f s``;
val _ = showTerm "itree_rep_abs_itree_unfold_err_path_typed"
  ``itree_rep (itree_abs (itree_unfold_err_path
     (f :'seed -> ('a,'e,'r,'seed) itree_next)
     (err :('e -> 'a -> bool) # ('e -> 'a -> 'r) # ('e -> 'r))
     (s :'seed))) = itree_unfold_err_path f err s``
