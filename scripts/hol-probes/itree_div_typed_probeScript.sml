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
