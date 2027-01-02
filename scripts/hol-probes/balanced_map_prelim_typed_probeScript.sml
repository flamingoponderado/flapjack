(* Typed captures for the preliminary local set/list/cardinality/good_cmp
   lemmas of balanced_mapScript.sml.  Statements are parsed from the pinned
   theory and printed with inferred types; this is source-review evidence, not
   a HOL-to-Lean equivalence proof. *)
load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib;
open listTheory pred_setTheory finite_mapTheory optionTheory sortingTheory;
open comparisonTheory balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_term label tm = (print (label ^ "="); print_term tm; print "\n");

val _ = emit_term "list_rel_lem1_typed" ``!f l l'.
  ~LIST_REL f l l'
  ⇒ ∃n. n ≤ LENGTH l ∧ n ≤ LENGTH l' ∧ LIST_REL f (TAKE n l) (TAKE n l') ∧
    ((n = LENGTH l ∧ n ≠ LENGTH l') ∨
     (n ≠ LENGTH l ∧ n = LENGTH l') ∨
     (n ≠ LENGTH l ∧ n ≠ LENGTH l' ∧ ~f (EL n l) (EL n l')))``;

val _ = emit_term "list_rel_lem2_typed" ``!f l l'.
  LIST_REL f l l'
  ⇒ ¬∃n. n ≤ LENGTH l ∧ n ≤ LENGTH l' ∧ LIST_REL f (TAKE n l) (TAKE n l') ∧
    ((n = LENGTH l ∧ n ≠ LENGTH l') ∨
     (n ≠ LENGTH l ∧ n = LENGTH l') ∨
     (n ≠ LENGTH l ∧ n ≠ LENGTH l' ∧ ~f (EL n l) (EL n l')))``;

val _ = emit_term "list_rel_thm0_typed" ``!f l l'.
  LIST_REL f l l' ⇔
  !n.
    ¬(n ≤ LENGTH l) ∨ ¬(n ≤ LENGTH l') ∨ ¬LIST_REL f (TAKE n l) (TAKE n l') ∨
    (n ≠ LENGTH l ∨ n = LENGTH l') ∧
    (n = LENGTH l ∨ n ≠ LENGTH l') ∧
    (n = LENGTH l ∨ n = LENGTH l' ∨ f (EL n l) (EL n l'))``;

val _ = emit_term "list_rel_thm_typed" ``!f l l'.
  LIST_REL f l l' ⇔
  !n.
    n ≤ LENGTH l ∧ n ≤ LENGTH l' ∧ LIST_REL f (TAKE n l) (TAKE n l') ∧
    (n ≠ LENGTH l ∨ n ≠ LENGTH l') ⇒
    (n ≠ LENGTH l ∧ n ≠ LENGTH l' ∧ f (EL n l) (EL n l'))``;

val _ = emit_term "TIMES_MIN_typed" ``!x y z. x * MIN y z = MIN (x * y) (x * z)``;

val _ = emit_term "FCARD_DISJOINT_UNION_typed" ``!m1 m2.
    DISJOINT (FDOM m1) (FDOM m2) ∨ DISJOINT (FDOM m2) (FDOM m1)
  ⇒ FCARD (FUNION m1 m2) = FCARD m1 + FCARD m2``;

val _ = emit_term "CARD_DISJOINT_UNION_typed" ``!s1 s2.
    FINITE s1 ∧ FINITE s2
  ⇒ DISJOINT s1 s2 ∨ DISJOINT s2 s1
  ⇒ CARD (s1 ∪ s2) = CARD s1 + CARD s2``;

val _ = emit_term "FCARD_DRESTRICT_typed" ``∀m s. FCARD (DRESTRICT m s) = CARD (FDOM m ∩ s)``;

val _ = emit_term "DELETE_INTER2_typed" ``∀s t x. t ∩ (s DELETE x) = s ∩ t DELETE x``;

val _ = emit_term "POS_CARD_HAS_MEM_typed" ``!s. FINITE s ⇒ 0 < CARD s ⇒ ?x. x ∈ s``;

val _ = emit_term "good_cmp_same_typed" ``!cmp x. good_cmp cmp ⇒ cmp x x = Equal``;

val _ = emit_term "good_cmp_eq_sym_typed" ``!cmp x y.
  good_cmp cmp ∧ cmp x y = Equal ⇒ cmp y x = Equal``;

val _ = emit_term "good_cmp_eq_trans_typed" ``!cmp x y z.
  good_cmp cmp ∧ cmp x y = Equal ∧ cmp y z = Equal ⇒ cmp x z = Equal``;

val _ = emit_term "good_cmp_greater_antisym_typed" ``!cmp x y.
  good_cmp cmp ∧ cmp x y = Greater ∧ cmp y x = Greater ⇒ F``;

val _ = emit_term "good_cmp_less_antisym_typed" ``!cmp x y.
  good_cmp cmp ∧ cmp x y = Less ∧ cmp y x = Less ⇒ F``;

val _ = emit_term "if_some_none_eq_typed" ``∀b1 x1 b2 x2.
  (if b1 then SOME x1 else NONE) = (if b2 then SOME x2 else NONE) ⇔
  (b1 = b2) ∧ (b1 ∧ b2 ⇒ x1 = x2)``;

val _ = OS.Process.exit OS.Process.success;
