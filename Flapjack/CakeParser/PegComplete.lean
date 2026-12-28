module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Basic
public import Flapjack.Misc.Location.Merge
public import Flapjack.Misc.ListEl
public import Flapjack.Misc.Peg
public import Flapjack.Misc.PegLaws
public import Flapjack.CakeParser.ParseTree
public import Flapjack.CakeParser.PegCml
public import Flapjack.CakeParser.PegActions
public import Flapjack.CakeParser.CmlGrammar
public import Flapjack.Misc.GrammarTheory

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

Ported here: the pair/list helpers that need no PEG machinery, the
`peg_eval_tok` family, the `ptree_head` token law, the left-insertion location
laws (`ptree_loc_left_insert1`, `ptree_loc_left_insert2`,
`ptree_loc_left_insert`) and `left_insert_mk_linfix`. The remaining `seql`,
`tokSymP`, `*_input_monotone` and `completeness` statements still wait on their
prerequisites. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Basis.Pure.MlString

/-- HOL types are always inhabited; this instance lets the reviewed `holLast`
    stand for HOL's total `LAST` on spans. -/
instance : Nonempty Locs := ⟨.locs .unknownPt .unknownPt⟩

/-- Original `ALL_FST_NEQ`: a pair never equals `(x, y)` for any `y` exactly
    when its first component differs from `x`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ALL_FST_NEQ"]
theorem allFstNeq {α β : Type} (p : α × β) (x : α) :
    (∀ y, p ≠ (x, y)) ↔ ∃ x0 y, p = (x0, y) ∧ x0 ≠ x := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_NEQ`: the first component differs from `x` exactly when the
    pair is `(x0, y)` with `x0 ≠ x`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_NEQ"]
theorem fstNeq {α β : Type} (p : α × β) (x : α) :
    p.1 ≠ x ↔ ∃ x0 y, p = (x0, y) ∧ x0 ≠ x := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `MAP_EQ_CONS` (source-local): a mapped list is a cons exactly when
    the source is a cons with matching head and mapped tail. This is HOL's
    `MAP_EQ_CONS` restated over the same variable order. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "MAP_EQ_CONS"]
theorem mapEqCons {α β : Type} (f : α → β) (l : List α) (h : β) (t : List β) :
    List.map f l = h :: t ↔ ∃ h0 t0, l = h0 :: t0 ∧ f h0 = h ∧ List.map f t0 = t :=
  List.map_eq_cons_iff

/-- Original `elim_disjineq` (source-local): a disjunction with an inequality is
    the implication from equality. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "elim_disjineq"]
theorem elimDisjIneq {α : Type} (p : Prop) (x y : α) :
    (p ∨ x ≠ y) ↔ (x = y → p) := by
  by_cases h : x = y
  · simp [h]
  · simp [h]

/-- Original `FST_EQ`: a pair's first component equals `x` exactly when the pair
    is `(x, y)` for some `y`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_EQ"]
theorem fstEq {α β : Type} (p : α × β) (x : α) :
    p.1 = x ↔ ∃ y, p = (x, y) := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_IN`: membership of a pair's first component. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_IN"]
theorem fstIn {α β : Type} (p : α × β) (s : Set α) :
    p.1 ∈ s ↔ ∃ tk l, p = (tk, l) ∧ tk ∈ s := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_NOTIN`: non-membership of a pair's first component. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_NOTIN"]
theorem fstNotIn {α β : Type} (p : α × β) (s : Set α) :
    p.1 ∉ s ↔ ∃ tk l, p = (tk, l) ∧ tk ∉ s := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `disjImpI` (source-local): a disjunction with a negated left side is
    the implication. HOL's bool formulas are rendered as Lean Props. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "disjImpI"]
theorem disjImpI (p q : Prop) : (¬p ∨ q) ↔ (p → q) := by
  constructor
  · intro h hp
    cases h with
    | inl hn => exact absurd hp hn
    | inr hq => exact hq
  · intro h
    by_cases hp : p
    · exact Or.inr (h hp)
    · exact Or.inl hp

/-- Original `elim_det` (source-local): a predicate that holds exactly at `y`
    holds at `y`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "elim_det"]
theorem elimDet {α : Type} (P : α → Prop) (y : α) (h : ∀ x, P x ↔ x = y) : P y := by
  rw [h y]

/-- Original `pmap_EQ`: the pair map `f ## g` inverts on components. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "pmap_EQ"]
theorem pmapEq {α β γ δ : Type} (x : γ) (y : δ) (f : α → γ) (g : β → δ)
    (p : α × β) :
    (x, y) = Prod.map f g p ↔ ∃ x0 y0, p = (x0, y0) ∧ x = f x0 ∧ y = g y0 := by
  obtain ⟨p1, p2⟩ := p
  simp only [Prod.map]
  constructor
  · intro h
    injection h with hx hy
    exact ⟨p1, p2, rfl, hx, hy⟩
  · rintro ⟨x0, y0, h1, hx, hy⟩
    cases h1
    exact Prod.ext hx hy

/-- Original `leftLoc_def` (source-local definition): the left endpoint of a
    span. HOL defines it with a wildcard; the Lean equation quantifies both
    endpoints so the statement is the same universal equation. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftLoc_def"]
def leftLoc : Locs → Locn
  | .locs l1 _ => l1

/-- Original `rightLoc_def` (source-local definition): the right endpoint of a
    span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "rightLoc_def"]
def rightLoc : Locs → Locn
  | .locs _ l2 => l2

/-- Original `merge_locs_LR`: a span merge keeps the left endpoint of the first
    span and the right endpoint of the second. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "merge_locs_LR"]
theorem mergeLocsLR (l1 l2 : Locs) :
    mergeLocs l1 l2 = .locs (leftLoc l1) (rightLoc l2) := by
  cases l1 with
  | locs a b =>
    cases l2 with
    | locs c d => rfl

/-- Original `leftLoc_merge_locs`: merging does not change the left endpoint. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftLoc_merge_locs"]
theorem leftLoc_mergeLocs (l1 l2 : Locs) :
    leftLoc (mergeLocs l1 l2) = leftLoc l1 := by
  rw [mergeLocsLR]
  cases l1 with
  | locs a b => rfl

/-- Original `rightLoc_merge_locs`: merging does not change the right endpoint
    of the second span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "rightLoc_merge_locs"]
theorem rightLoc_mergeLocs (l1 l2 : Locs) :
    rightLoc (mergeLocs l1 l2) = rightLoc l2 := by
  rw [mergeLocsLR]
  cases l2 with
  | locs c d => rfl

/-- Original `list_case_lemma` (source-local): a singleton list equals a case
    split on a list exactly when the list is a cons and the singleton matches the
    branch. HOL's `HD`/`TL` are rendered by the reviewed `holHd` (needs the
    `Nonempty` instance standing for HOL's always-inhabited types) and `List.tail`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "list_case_lemma"
  (total_function_inhabitants := [α])]
theorem listCaseLemma {α : Type} [Nonempty α] (x : α) (a : List α)
    (f : α → List α → List α) :
    ([x] = match a with | [] => [] | h :: t => f h t) ↔
      a ≠ [] ∧ [x] = f (holHd a) a.tail := by
  cases a with
  | nil => simp
  | cons h t => simp [holHd]

/-- Original `option_case_eq` (source-local): an option case split equals `v`
    exactly on the matching branch. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "option_case_eq"]
theorem optionCaseEq {α β : Type} (optv : Option α) (n v : β) (sf : α → β) :
    (Option.casesOn optv n sf = v) ↔
      (optv = none ∧ n = v) ∨ ∃ v0, optv = some v0 ∧ sf v0 = v := by
  cases optv with
  | none => simp
  | some a => simp

/-- Original `merge_list_locs_HDLAST`: merging a nonempty list of spans equals
    merging the head with the last span. HOL's `LAST` is rendered by the reviewed
    `holLast`, which needs the `Nonempty Locs` instance above. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "merge_list_locs_HDLAST"]
theorem mergeListLocsHDLAST :
    ∀ (t : List Locs) (h : Locs),
      mergeListLocs (h :: t) = mergeLocs h (holLast (h :: t)) := by
  intro t
  induction t with
  | nil =>
    intro h
    simp [mergeListLocs, holLast, mergeLocs]
  | cons y ys ih =>
    intro h
    cases ys with
    | nil =>
      simp [mergeListLocs, holLast]
    | cons z zs =>
      simp only [mergeListLocs]
      rw [ih h]
      rw [holLastCons.2 h z zs, holLastCons.2 h y (z :: zs), holLastCons.2 y z zs]

/-- Original `FLAT_EQ_CONS` (source-local): a flattened list of lists is a cons
    exactly when the list is a prefix of empty lists, then a list starting with
    the head, then a suffix whose flattening is the tail. HOL's `FLAT` is
    rendered by `List.flatten` and `EVERY ((=) [])` by `List.all`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FLAT_EQ_CONS"]
theorem flatEqCons {α : Type} :
    ∀ (ll : List (List α)) (h : α) (t : List α),
      List.flatten ll = h :: t ↔
        ∃ p t0 s, ll = p ++ [h :: t0] ++ s ∧ p.all (fun l => l = []) = true ∧
          List.flatten (t0 :: s) = t := by
  intro ll
  induction ll with
  | nil =>
    intro h t
    simp
  | cons l0 ll' ih =>
    intro h t
    rw [List.flatten_cons]
    constructor
    · intro hf
      cases l0 with
      | nil =>
        simp only [List.nil_append] at hf
        obtain ⟨p, t0, s, hll, hp, hfl⟩ := ih h t |>.mp hf
        exact ⟨[] :: p, t0, s, by simp [hll], by simp [hp], hfl⟩
      | cons a l0' =>
        simp only [List.cons_append, List.cons.injEq] at hf
        obtain ⟨ha, ht⟩ := hf
        have hcons : (a :: l0') :: ll' = [] ++ [h :: l0'] ++ ll' := by
          rw [ha]
          simp
        have hfl : List.flatten (l0' :: ll') = t := by
          rw [← ht]
          rfl
        exact ⟨[], l0', ll', hcons, by simp, hfl⟩
    · rintro ⟨p, t0, s, hll, hp, hfl⟩
      cases p with
      | nil =>
        simp only [List.nil_append] at hll hp
        injection hll with hl0 hrest
        subst hl0 hrest
        rw [← hfl]
        rfl
      | cons q p' =>
        simp only [List.cons_append, List.all_cons, Bool.and_eq_true] at hll hp
        injection hll with hl0 hrest
        have hqnil : q = [] := by simpa using hp.1
        subst hl0 hrest
        rw [hqnil]
        simp only [List.nil_append]
        exact ih h t |>.mpr ⟨p', t0, s, rfl, hp.2, hfl⟩

/-! ## Left insertion and leftmost descent over the CakeML parse-tree instance

The original `left_insert1`/`left_insert2`/`left_insert`/`leftmost` helpers
rebuild a left-recursive spine after a PEG `rpt` has produced the operand list.
They are stated over the CakeML instantiation of the generic `parsetree`
(`Lf`/`Nd` with `MMLnonT` and `token`), which is the Lean `ParseTree` carrier;
`mkNT` is the original `INL : MMLnonT -> NT` overload, rendered as `Sum.inl`. -/

/-- Original `left_insert1_def`: insert `pt` at the leftmost position of a
    `nEapp` spine, merging the source spans.  `ptree_loc` is
    `ParseTree.location` and `mkNd` is `ParseTree.ParseTree.mkNode`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert1_def"]
def leftInsert1 (pt : ParseTree) : ParseTree → ParseTree
  | .leaf symbol loc => .leaf symbol (mergeLocs pt.location loc)
  | .node n loc subs =>
    match subs with
    | [] => .node n (mergeLocs pt.location loc) [pt]
    | [x] => ParseTree.mkNode n [ParseTree.mkNode n [pt], x]
    | x :: xs => ParseTree.mkNode n (leftInsert1 pt x :: xs)

/-- Original `left_insert1_FOLDL`: left insertion commutes with the left fold
    that rebuilds a left-recursive spine. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert1_FOLDL"]
theorem leftInsert1_foldl (P : Nonterminal) (pt : ParseTree) :
    ∀ (acc : ParseTree) (arg : List ParseTree),
      leftInsert1 pt (arg.foldl (fun a b => ParseTree.mkNode (.inl P) [a, b]) acc) =
        arg.foldl (fun a b => ParseTree.mkNode (.inl P) [a, b]) (leftInsert1 pt acc) := by
  intro acc arg
  induction arg generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (ParseTree.mkNode (.inl P) [acc, a])]
    simp [leftInsert1, ParseTree.mkNode]

/-- Original `ptree_loc_mkNd`: the span of a rebuilt node is the span of its
    children. -/
@[simp, hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptree_loc_mkNd"]
theorem location_mkNode (subs : List ParseTree) (n : Rule) :
    (ParseTree.mkNode n subs).location = ParseTree.listLocation subs := rfl

/-- Original `left_insert2_def`: insert a `nTbase` tree at the leftmost position
    of a `nDType` spine. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert2_def"]
def leftInsert2 (pt : ParseTree) : ParseTree → ParseTree
  | .leaf symbol loc => .leaf symbol (mergeLocs pt.location loc)
  | .node n loc subs =>
    match subs with
    | [] => .node n (mergeLocs pt.location loc) [pt]
    | [.node _ _ [tyop]] => ParseTree.mkNode n [ParseTree.mkNode n [pt], tyop]
    | x :: ys => ParseTree.mkNode n (leftInsert2 pt x :: ys)

/-- Original `left_insert2_FOLDL`: left insertion into a `nDType` spine
    commutes with the left fold. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert2_FOLDL"]
theorem leftInsert2_foldl (P : Nonterminal) (pt : ParseTree) :
    ∀ (acc : ParseTree) (arg : List ParseTree),
      leftInsert2 pt (arg.foldl (fun a b => ParseTree.mkNode (.inl P) [a, b]) acc) =
        arg.foldl (fun a b => ParseTree.mkNode (.inl P) [a, b]) (leftInsert2 pt acc) := by
  intro acc arg
  induction arg generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (ParseTree.mkNode (.inl P) [acc, a])]
    simp [leftInsert2, ParseTree.mkNode]

/-- Original `left_insert_def`: insert `c` at the leftmost position of a
    left-associative spine headed by `p`, with `sep` as the separator. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert_def"]
def leftInsert : ParseTree → Rule → ParseTree → ParseTree → ParseTree
  | .leaf symbol loc, _, _, c => .leaf symbol (mergeLocs c.location loc)
  | .node n loc subs, p, sep, c =>
    if n ≠ p then .node n (mergeLocs c.location loc) subs
    else
      match subs with
      | [c0] => ParseTree.mkNode p [ParseTree.mkNode p [c], sep, c0]
      | [p', s', c'] => ParseTree.mkNode p [leftInsert p' p sep c, s', c']
      | _ => .node n (mergeLocs c.location loc) subs

/-- Original `left_insert_mkNd`: the two rebuilt-node shapes of `left_insert`. -/
@[simp, hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert_mkNd"]
theorem leftInsert_mkNode (n : Rule) (sep c c0 p' s' c' : ParseTree) :
    leftInsert (ParseTree.mkNode n [c0]) n sep c =
        ParseTree.mkNode n [ParseTree.mkNode n [c], sep, c0] ∧
      leftInsert (ParseTree.mkNode n [p', s', c']) n sep c =
        ParseTree.mkNode n [leftInsert p' n sep c, s', c'] := by
  constructor
  · simp [leftInsert, ParseTree.mkNode]
  · simp [leftInsert, ParseTree.mkNode]

/-- Original `left_insert1_mkNd`: left insertion into a single-child `nEapp`
    spine. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert1_mkNd"]
theorem leftInsert1_mkNode (pt1 pt2 : ParseTree) :
    leftInsert1 pt1 (ParseTree.mkNode (.inl Nonterminal.nEapp) [pt2]) =
      ParseTree.mkNode (.inl Nonterminal.nEapp)
        [ParseTree.mkNode (.inl Nonterminal.nEapp) [pt1], pt2] := by
  simp [leftInsert1, ParseTree.mkNode]

/-- Original `left_insert2_mkNd`: left insertion into a single-child `nDType`
    spine over a one-child node. -/
@[simp, hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert2_mkNd"]
theorem leftInsert2_mkNode (bpt sub : ParseTree) (n : Rule) :
    leftInsert2 bpt (ParseTree.mkNode (.inl Nonterminal.nDType) [ParseTree.mkNode n [sub]]) =
      ParseTree.mkNode (.inl Nonterminal.nDType)
        [ParseTree.mkNode (.inl Nonterminal.nDType) [bpt], sub] := by
  simp [leftInsert2, ParseTree.mkNode]

/-- Original `leftmost_def`: descend to the leftmost `nTbase` leaf.  HOL's
    `HD args` is only read under the non-empty guard, so its unspecified `ARB`
    default is rendered by an unreachable explicit `headD` default. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftmost_def"]
def leftmost : ParseTree → ParseTree
  | .leaf symbol loc => .leaf symbol loc
  | .node n loc args =>
    if args ≠ [] ∧ n = .inl Nonterminal.nTbase then
      args.headD (.leaf (.inl (.inl Nonterminal.nTbase)) loc)
    else
      match args with
      | [] => .node n loc args
      | h :: _ => leftmost h

/-- Original `leftmost_mkNd_DType`: the leftmost leaf of a `nDType` node is the
    leftmost leaf of its first child. -/
@[simp, hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftmost_mkNd_DType"]
theorem leftmost_mkNode_DType (cs : List ParseTree) (c : ParseTree) :
    leftmost (ParseTree.mkNode (.inl Nonterminal.nDType) (c :: cs)) = leftmost c := by
  simp [leftmost, ParseTree.mkNode]

/-- Original `leftmost_mkNd_Tbase`: a `nTbase` node's leftmost leaf is its first
    child. -/
@[simp, hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftmost_mkNd_Tbase"]
theorem leftmost_mkNode_Tbase (xs : List ParseTree) (x : ParseTree) :
    leftmost (ParseTree.mkNode (.inl Nonterminal.nTbase) (x :: xs)) = x := by
  simp [leftmost, ParseTree.mkNode]

/-- Original `leftmost_FOLDL`: a left fold of `nDType` nodes keeps the leftmost
    leaf of the accumulator. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftmost_FOLDL"]
theorem leftmost_foldl :
    ∀ (acc : ParseTree) (args : List ParseTree),
      leftmost (args.foldl (fun a b => ParseTree.mkNode (.inl Nonterminal.nDType) [a, b]) acc) =
        leftmost acc := by
  intro acc args
  induction args generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (ParseTree.mkNode (.inl Nonterminal.nDType) [acc, a])]
    simp [leftmost_mkNode_DType]

/-! ## Location laws for the left-insertion helpers

The original `ptree_loc_left_insert1`, `ptree_loc_left_insert2`,
`ptree_loc_left_insert` and `left_insert_mk_linfix` rebuild a left-recursive
spine and track the merged source span. HOL proves them by recursion over the
generic `(α, β, locs) parsetree`; here the carrier is the CakeML instantiation
`ParseTree`, whose `valid_locs` invariant is `ParseTree.validLocs`. The private
helpers below unfold `leftInsert1`/`leftInsert2`/`leftInsert` on the concrete
child-list shapes that the recursion distinguishes. -/

/-- The span of a one-element child list. -/
theorem listLocation_single (x : ParseTree) :
    ParseTree.listLocation [x] = x.location := by
  cases x with
  | leaf s l => rfl
  | node r l c => rfl

/-- A two-or-more-element child list starts at its head's span and continues at
    the tail's span. -/
theorem listLocation_cons_cons (a b : ParseTree) (rest : List ParseTree) :
    ParseTree.listLocation (a :: b :: rest) =
      mergeLocs a.location (ParseTree.listLocation (b :: rest)) := by
  cases rest with
  | nil =>
    simp only [ParseTree.listLocation, ParseTree.location]
    rw [mergeLocsLR]
    rfl
  | cons c cs =>
    simp only [ParseTree.listLocation, ParseTree.location, List.getLast?_cons_cons]
    rw [mergeLocsLR]
    rfl

/-- A non-empty child list starts at its head's span. -/
theorem leftLoc_listLocation_cons (a : ParseTree) (rest : List ParseTree) :
    leftLoc (ParseTree.listLocation (a :: rest)) = leftLoc a.location := by
  cases rest with
  | nil => rw [listLocation_single]
  | cons b bs =>
    simp only [ParseTree.listLocation]
    rfl

/-- A rebuilt node's span over a single child is that child's span. -/
theorem location_mkNode_single (n : Rule) (a : ParseTree) :
    (ParseTree.mkNode n [a]).location = a.location := by
  rw [ParseTree.mkNode]
  exact listLocation_single a

/-- A rebuilt node's span over two or more children. -/
theorem location_mkNode_cons_cons (n : Rule) (a b : ParseTree) (rest : List ParseTree) :
    (ParseTree.mkNode n (a :: b :: rest)).location =
      mergeLocs a.location (ParseTree.listLocation (b :: rest)) := by
  rw [ParseTree.mkNode]
  exact listLocation_cons_cons a b rest

/-- Merging keeps only the first span's left end. -/
theorem mergeLocs_fst (a b c : Locs) : mergeLocs (mergeLocs a b) c = mergeLocs a c := by
  cases a with
  | locs a1 a2 =>
    cases b with
    | locs b1 b2 =>
      cases c with
      | locs c1 c2 => rfl

/-- Merging keeps only the last span's right end. -/
theorem mergeLocs_snd (a b c : Locs) : mergeLocs a (mergeLocs b c) = mergeLocs a c := by
  cases a with
  | locs a1 a2 =>
    cases b with
    | locs b1 b2 =>
      cases c with
      | locs c1 c2 => rfl

theorem leftInsert1_node_nil (subpt : ParseTree) (n : Rule) (loc : Locs) :
    leftInsert1 subpt (.node n loc []) = .node n (mergeLocs subpt.location loc) [subpt] := by
  simp [leftInsert1]

theorem leftInsert1_node_single (subpt x : ParseTree) (n : Rule) (loc : Locs) :
    leftInsert1 subpt (.node n loc [x]) =
      ParseTree.mkNode n [ParseTree.mkNode n [subpt], x] := by
  simp [leftInsert1]

theorem leftInsert1_node_cons (subpt x y : ParseTree) (ys : List ParseTree)
    (n : Rule) (loc : Locs) :
    leftInsert1 subpt (.node n loc (x :: y :: ys)) =
      ParseTree.mkNode n (leftInsert1 subpt x :: y :: ys) := by
  simp [leftInsert1]

/-- Left insertion never changes the left endpoint of the rebuilt spine. -/
theorem leftLoc_leftInsert1_location (subpt : ParseTree) (pt : ParseTree) :
    leftLoc (leftInsert1 subpt pt).location = leftLoc subpt.location := by
  refine ParseTree.rec (motive_1 := fun pt =>
      leftLoc (leftInsert1 subpt pt).location = leftLoc subpt.location)
    (motive_2 := fun pts => ∀ x ∈ pts,
      leftLoc (leftInsert1 subpt x).location = leftLoc subpt.location) ?_ ?_ ?_ ?_ pt
  · intro s l
    rfl
  · intro n loc subs ih
    cases subs with
    | nil =>
      rw [leftInsert1_node_nil]
      rfl
    | cons x xs =>
      cases xs with
      | nil =>
        rw [leftInsert1_node_single, location_mkNode_cons_cons,
          leftLoc_mergeLocs, location_mkNode_single]
      | cons y ys =>
        rw [leftInsert1_node_cons, location_mkNode_cons_cons,
          leftLoc_mergeLocs]
        exact ih x (by simp)
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

/-- Original `ptree_loc_left_insert1` (`pegCompleteScript.sml:355`): inserting
    a tree at the leftmost position of an `nEapp` spine merges the inserted
    tree's span with the spine's span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptree_loc_left_insert1"]
theorem location_leftInsert1 (subpt : ParseTree) (pt : ParseTree)
    (hv : ParseTree.validLocs pt) :
    (leftInsert1 subpt pt).location = mergeLocs subpt.location pt.location := by
  refine ParseTree.rec (motive_1 := fun pt => ParseTree.validLocs pt →
      (leftInsert1 subpt pt).location = mergeLocs subpt.location pt.location)
    (motive_2 := fun pts => ∀ x ∈ pts, ParseTree.validLocs x →
      (leftInsert1 subpt x).location = mergeLocs subpt.location x.location) ?_ ?_ ?_ ?_ pt hv
  · intro s l _
    rfl
  · intro n loc subs ih hv
    rw [ParseTree.validLocs.eq_def] at hv
    obtain ⟨hloc, hchildren⟩ := hv
    cases subs with
    | nil =>
      rw [leftInsert1_node_nil]
      subst hloc
      rfl
    | cons x xs =>
      cases xs with
      | nil =>
        rw [leftInsert1_node_single]
        subst hloc
        rw [location_mkNode_cons_cons, location_mkNode_single, listLocation_single,
          ParseTree.location]
      | cons y ys =>
        rw [leftInsert1_node_cons]
        subst hloc
        rw [location_mkNode_cons_cons]
        rw [ih x (by simp) (hchildren x (by simp))]
        rw [ParseTree.location, mergeLocs_fst, listLocation_cons_cons, mergeLocs_snd]
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

theorem leftInsert2_node_nil (subpt : ParseTree) (n : Rule) (loc : Locs) :
    leftInsert2 subpt (.node n loc []) = .node n (mergeLocs subpt.location loc) [subpt] := by
  simp [leftInsert2]

theorem leftInsert2_node_tyop (subpt tyop : ParseTree) (n k : Rule) (loc l : Locs) :
    leftInsert2 subpt (.node n loc [.node k l [tyop]]) =
      ParseTree.mkNode n [ParseTree.mkNode n [subpt], tyop] := by
  simp [leftInsert2]

theorem leftInsert2_node_single_leaf (subpt : ParseTree) (n : Rule) (loc : Locs)
    (s : Rule ⊕ Token) (l : Locs) :
    leftInsert2 subpt (.node n loc [.leaf s l]) =
      ParseTree.mkNode n [leftInsert2 subpt (.leaf s l)] := by
  simp [leftInsert2]

theorem leftInsert2_node_single_node_nil (subpt : ParseTree) (n k : Rule)
    (loc l : Locs) :
    leftInsert2 subpt (.node n loc [.node k l []]) =
      ParseTree.mkNode n [leftInsert2 subpt (.node k l [])] := by
  simp [leftInsert2]

theorem leftInsert2_node_single_node_cons (subpt : ParseTree) (n k : Rule)
    (loc l : Locs) (a b : ParseTree) (rest : List ParseTree) :
    leftInsert2 subpt (.node n loc [.node k l (a :: b :: rest)]) =
      ParseTree.mkNode n [leftInsert2 subpt (.node k l (a :: b :: rest))] := by
  simp [leftInsert2]

theorem leftInsert2_node_cons_cons (subpt x y : ParseTree) (ys : List ParseTree)
    (n : Rule) (loc : Locs) :
    leftInsert2 subpt (.node n loc (x :: y :: ys)) =
      ParseTree.mkNode n (leftInsert2 subpt x :: y :: ys) := by
  simp [leftInsert2]

/-- Original `ptree_loc_left_insert2` (`pegCompleteScript.sml:472`): inserting
    a tree at the leftmost position of an `nDType` spine merges the inserted
    tree's span with the spine's span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptree_loc_left_insert2"]
theorem location_leftInsert2 (bpt : ParseTree) (dpt : ParseTree)
    (hv : ParseTree.validLocs dpt) :
    (leftInsert2 bpt dpt).location = mergeLocs bpt.location dpt.location := by
  refine ParseTree.rec (motive_1 := fun pt => ParseTree.validLocs pt →
      (leftInsert2 bpt pt).location = mergeLocs bpt.location pt.location)
    (motive_2 := fun pts => ∀ x ∈ pts, ParseTree.validLocs x →
      (leftInsert2 bpt x).location = mergeLocs bpt.location x.location) ?_ ?_ ?_ ?_ dpt hv
  · intro s l _
    rfl
  · intro n loc subs ih hv
    rw [ParseTree.validLocs.eq_def] at hv
    obtain ⟨hloc, hchildren⟩ := hv
    cases subs with
    | nil =>
      rw [leftInsert2_node_nil]
      subst hloc
      simp only [ParseTree.location]
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | leaf s l =>
          rw [leftInsert2_node_single_leaf]
          subst hloc
          rw [location_mkNode_single,
            ih (.leaf s l) (by simp) (hchildren (.leaf s l) (by simp)),
            listLocation_single]
          simp only [ParseTree.location]
        | node k l subs2 =>
          cases subs2 with
          | nil =>
            rw [leftInsert2_node_single_node_nil]
            subst hloc
            rw [location_mkNode_single,
              ih (.node k l []) (by simp) (hchildren (.node k l []) (by simp)),
              listLocation_single]
            simp only [ParseTree.location]
          | cons tyop rest =>
            cases rest with
            | nil =>
              rw [leftInsert2_node_tyop]
              subst hloc
              rw [location_mkNode_cons_cons, location_mkNode_single,
                listLocation_single]
              have hinner := hchildren (.node k l [tyop]) (by simp)
              rw [ParseTree.validLocs.eq_def] at hinner
              obtain ⟨hl, -⟩ := hinner
              simp only [ParseTree.location, hl, listLocation_single]
            | cons t2 rest2 =>
              rw [leftInsert2_node_single_node_cons]
              subst hloc
              rw [location_mkNode_single,
                ih (.node k l (tyop :: t2 :: rest2)) (by simp)
                  (hchildren (.node k l (tyop :: t2 :: rest2)) (by simp)),
                listLocation_single]
              simp only [ParseTree.location]
      | cons y ys =>
        rw [leftInsert2_node_cons_cons]
        subst hloc
        rw [location_mkNode_cons_cons,
          ih x (by simp) (hchildren x (by simp)), mergeLocs_fst]
        simp only [ParseTree.location]
        rw [listLocation_cons_cons, mergeLocs_snd]
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

theorem leftInsert_node_eq_three (n : Rule) (loc : Locs) (sep c p' s' c' : ParseTree) :
    leftInsert (.node n loc [p', s', c']) n sep c =
      ParseTree.mkNode n [leftInsert p' n sep c, s', c'] := by
  rw [leftInsert.eq_def]
  simp only [ite_eq_right (show ¬ (n ≠ n) from fun h => h rfl)]

/-- Original `ptree_loc_left_insert` (`pegCompleteScript.sml:601`): inserting a
    tree at the leftmost position of a left-associative spine merges the
    inserted tree's span (the last argument) with the spine's span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptree_loc_left_insert"]
theorem location_leftInsert (bpt : ParseTree) (n : Rule) (sep c : ParseTree)
    (hv : ParseTree.validLocs bpt) :
    (leftInsert bpt n sep c).location = mergeLocs c.location bpt.location := by
  refine ParseTree.rec (motive_1 := fun pt => ParseTree.validLocs pt →
      (leftInsert pt n sep c).location = mergeLocs c.location pt.location)
    (motive_2 := fun pts => ∀ x ∈ pts, ParseTree.validLocs x →
      (leftInsert x n sep c).location = mergeLocs c.location x.location) ?_ ?_ ?_ ?_ bpt hv
  · intro s l _
    rfl
  · intro m loc subs ih hv
    rw [ParseTree.validLocs.eq_def] at hv
    obtain ⟨hloc, hchildren⟩ := hv
    by_cases hmn : m = n
    · subst hmn
      cases subs with
      | nil =>
        rw [leftInsert.eq_def]
        simp only [ite_eq_right (show ¬ (m ≠ m) from fun h => h rfl)]
        subst hloc
        simp only [ParseTree.location]
      | cons a as =>
        cases as with
        | nil =>
          rw [leftInsert.eq_def]
          simp only [ite_eq_right (show ¬ (m ≠ m) from fun h => h rfl)]
          subst hloc
          simp only [ParseTree.location, ParseTree.mkNode, listLocation_cons_cons,
            listLocation_single, mergeLocs_snd]
        | cons b bs =>
          cases bs with
          | nil =>
            rw [leftInsert.eq_def]
            simp only [ite_eq_right (show ¬ (m ≠ m) from fun h => h rfl)]
            subst hloc
            simp only [ParseTree.location]
          | cons d ds =>
            cases ds with
            | nil =>
              rw [leftInsert.eq_def]
              simp only [ite_eq_right (show ¬ (m ≠ m) from fun h => h rfl)]
              subst hloc
              rw [location_mkNode_cons_cons,
                ih a (by simp) (hchildren a (by simp)), mergeLocs_fst]
              simp only [ParseTree.location, listLocation_cons_cons, mergeLocs_snd]
            | cons e es =>
              rw [leftInsert.eq_def]
              simp only [ite_eq_right (show ¬ (m ≠ m) from fun h => h rfl)]
              subst hloc
              simp only [ParseTree.location]
    · rw [leftInsert.eq_def]
      simp only [ite_eq_left hmn]
      subst hloc
      simp only [ParseTree.location]
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

/-- Original `left_insert_mk_linfix` (`pegCompleteScript.sml:665`): left
    insertion distributes over the left-associative `mk_linfix` spine.
    `PegActions.mkLinfix` is the CakeML instance of HOL's generic `mk_linfix`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "left_insert_mk_linfix"]
theorem leftInsert_mkLinfix (c : ParseTree) (s : ParseTree) (arg : List ParseTree)
    (acc : ParseTree) (N : Rule) :
    leftInsert (PegActions.mkLinfix N acc arg) N s c =
      PegActions.mkLinfix N (leftInsert acc N s c) arg := by
  have key : ∀ (m : Nat), ∀ (arg : List ParseTree), arg.length = m →
      ∀ acc : ParseTree,
        leftInsert (PegActions.mkLinfix N acc arg) N s c =
          PegActions.mkLinfix N (leftInsert acc N s c) arg := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro arg hlen acc
      cases arg with
      | nil => rfl
      | cons op rest =>
        cases rest with
        | nil => rfl
        | cons value rest' =>
          have hlt : rest'.length < m := by
            simp at hlen ⊢
            omega
          simp only [PegActions.mkLinfix]
          rw [ih rest'.length hlt rest' rfl
            (ParseTree.mkNode N [acc, op, value])]
          rw [ParseTree.mkNode, leftInsert_node_eq_three]
  exact key arg.length arg rfl acc

/-! The `tok` evaluation laws (`pegCompleteScript.sml:146-157`).  HOL writes the
    rejecting test as `¬P tk` for a `bool`-valued `P`; Lean states it as
    `P tk = false`, the same rendering as `peg_eval_tok_NONE` in
    `Flapjack.Misc.Peg`. -/

/-- Original `peg_eval_tok_CONS_NONE[simp]` (`pegCompleteScript.sml:146`). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_tok_CONS_NONE"]
theorem peg_eval_tok_CONS_NONE {α β γ ε : Type} (G : Peg α β γ ε)
    (h : α × Locs) (t : List (α × Locs)) (P : α → Bool) (f : α × Locs → γ)
    (fl : Locs) (fe : ε) :
    PegEval G (h :: t, .tok P f) (.failure fl fe) ↔
      ∃ (tk : α) (l : Locs), h = (tk, l) ∧ fl = l ∧ fe = G.tokFalse ∧ P tk = false := by
  rw [peg_eval_tok_NONE]
  constructor
  · rintro (⟨h', t', heq, hfl, hfe, hp⟩ | ⟨hne, _⟩)
    · obtain ⟨rfl, _⟩ := List.cons.inj heq
      exact ⟨h.1, h.2, rfl, hfl, hfe, hp⟩
    · exact absurd hne (by simp)
  · rintro ⟨tk, l, heq, hfl, hfe, hp⟩
    subst heq
    subst hfl
    subst hfe
    exact Or.inl ⟨(tk, fl), t, rfl, rfl, rfl, hp⟩

/-- Original `peg_eval_tok` (`pegCompleteScript.sml:153`), HOL's `SIMP_CONV`
    result over `peg_eval_cases`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_tok"]
theorem peg_eval_tok {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (P : α → Bool) (f : α × Locs → γ) (r : PegResult (List (α × Locs)) γ ε) :
    PegEval G (i0, .tok P f) r ↔
      (∃ (p1 : α) (p2 : Locs) (t : List (α × Locs)),
        i0 = (p1, p2) :: t ∧ r = .success t (f (p1, p2)) none ∧ P p1 = true) ∨
      (∃ (p1 : α) (p2 : Locs) (t : List (α × Locs)),
        i0 = (p1, p2) :: t ∧ r = .failure p2 G.tokFalse ∧ P p1 = false) ∨
      (i0 = [] ∧ r = .failure eof G.tokEof) := by
  constructor
  · intro h
    cases h with
    | tokSuccess e t P' f' hp =>
      exact Or.inl ⟨e.1, e.2, t, rfl, rfl, hp⟩
    | tokFailureF h' t P' f' hp =>
      exact Or.inr (Or.inl ⟨h'.1, h'.2, t, rfl, rfl, hp⟩)
    | tokFailureEof P' f' =>
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨p1, p2, t, rfl, rfl, hp⟩ | ⟨p1, p2, t, rfl, rfl, hp⟩ | ⟨rfl, rfl⟩)
    · exact PegEval.tokSuccess (p1, p2) t P f hp
    · exact PegEval.tokFailureF (p1, p2) t P f hp
    · exact PegEval.tokFailureEof P f

/-- Original `peg_eval_tok_NIL[simp]` (`pegCompleteScript.sml:157`). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_tok_NIL"]
theorem peg_eval_tok_NIL {α β γ ε : Type} (G : Peg α β γ ε) (P : α → Bool)
    (f : α × Locs → γ) (r : PegResult (List (α × Locs)) γ ε) :
    PegEval G ([], .tok P f) r ↔ r = .failure eof G.tokEof := by
  rw [peg_eval_tok]
  constructor
  · rintro (⟨p1, p2, t, hnil, _⟩ | ⟨p1, p2, t, hnil, _⟩ | ⟨_, hr⟩)
    · exact absurd hnil (by simp)
    · exact absurd hnil (by simp)
    · exact hr
  · intro hr
    exact Or.inr (Or.inr ⟨rfl, hr⟩)

/-- Original `ptree_head_eq_tok0` (`pegCompleteScript.sml:192`), local in the
    original: a parse tree's head is the token `tk` exactly when the tree is the
    leaf carrying it. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptree_head_eq_tok0"]
theorem ptree_head_eq_tok0 {α β γ : Type} (tk : α)
    (pt : Flapjack.Misc.Grammar.ParseTree α β γ) :
    Flapjack.Misc.Grammar.treeHead pt = .tok tk ↔
      ∃ l : γ, pt = .leaf (.tok tk, l) := by
  cases pt with
  | leaf p =>
    obtain ⟨s, l⟩ := p
    cases s with
    | tok t =>
      constructor
      · intro h
        simp only [Flapjack.Misc.Grammar.treeHead] at h
        cases h
        exact ⟨l, rfl⟩
      · rintro ⟨l', heq⟩
        cases heq
        rfl
    | nt r =>
      constructor
      · intro h
        simp only [Flapjack.Misc.Grammar.treeHead] at h
        exact absurd h (by simp)
      · rintro ⟨l', heq⟩
        simp at heq
  | node r xs =>
    constructor
    · intro h
      simp only [Flapjack.Misc.Grammar.treeHead] at h
      exact absurd h (by simp)
    · rintro ⟨l', heq⟩
      simp at heq

/-- Original `ptree_head_eq_tok[simp]` (`pegCompleteScript.sml:197`): both
    orientations of the leaf/token law. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptree_head_eq_tok" 197]
theorem ptree_head_eq_tok {α β γ : Type} (tk : α)
    (pt : Flapjack.Misc.Grammar.ParseTree α β γ) :
    (Flapjack.Misc.Grammar.treeHead pt = .tok tk ↔
        ∃ l : γ, pt = .leaf (.tok tk, l)) ∧
      (.tok tk = Flapjack.Misc.Grammar.treeHead pt ↔
        ∃ l : γ, pt = .leaf (.tok tk, l)) := by
  have headTok := ptree_head_eq_tok0 tk pt
  exact ⟨headTok, ⟨fun h => headTok.mp h.symm, fun h => (headTok.mpr h).symm⟩⟩
/-! ## The `choicel` decomposition laws -/

/-- Original `choicel_cons` (`pegCompleteScript.sml:118`): an ordered choice over
    a non-empty list decomposes into the head's result and, when the head fails,
    the tail's. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "choicel_cons"]
theorem pegEval_choicelCml_cons {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) (x : PegResult (List (α × Locs)) (List δ) ε) :
    PegEval G (i0, choicelCml (h :: t)) x ↔
      ∃ r, PegEval G (i0, h) r ∧
        ((∃ i ptl eo, r = .success i ptl eo ∧ x = r) ∨
         ∃ res2 fl1 fe1 i ptl eopt fl2 fe2,
           r = .failure fl1 fe1 ∧
           PegEval G (i0, choicelCml t) res2 ∧
           (res2 = .success i ptl eopt ∧
            x = .success i ptl (optmax maxErr (some (fl1, fe1)) eopt) ∨
            res2 = .failure fl2 fe2 ∧
            x = .failure (maxErr (fl1, fe1) (fl2, fe2)).1
              (maxErr (fl1, fe1) (fl2, fe2)).2)) := by
  rw [choicelCml, peg_eval_choice]
  constructor
  · rintro (⟨sr, hsr, his, rfl⟩ | ⟨i, r, eo, fl, fe, h1, h2, rfl⟩ |
      ⟨fl1, fe1, fl2, fe2, h1, h2, rfl⟩)
    · cases sr with
      | success i r eo =>
        exact ⟨.success i r eo, hsr, Or.inl ⟨i, r, eo, rfl, by simp [resultmap, sumID]⟩⟩
      | failure fl fe => simp [isSuccess] at his
    · exact ⟨.failure fl fe, h1, Or.inr ⟨.success i r eo, fl, fe, i, r, eo, eof, G.tokEof,
        rfl, h2, Or.inl ⟨rfl, by simp [sumID]⟩⟩⟩
    · exact ⟨.failure fl1 fe1, h1, Or.inr ⟨.failure fl2 fe2, fl1, fe1, [], [], none,
        fl2, fe2, rfl, h2, Or.inr ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨r, hr, hcase⟩
    rcases hcase with ⟨i, ptl, eo, rfl, rfl⟩ |
      ⟨res2, fl1, fe1, i, ptl, eopt, fl2, fe2, rfl, h2, hres⟩
    · exact Or.inl ⟨.success i ptl eo, hr, rfl, by simp [resultmap, sumID]⟩
    · rcases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨i, ptl, eopt, fl1, fe1, hr, h2, by simp [sumID]⟩)
      · exact Or.inr (Or.inr ⟨fl1, fe1, fl2, fe2, hr, h2, rfl⟩)

/-- Original `choicel_cons_NONE` (`pegCompleteScript.sml:134`): a failing
    ordered choice over a non-empty list fails exactly when the head and the
    tail both fail, at the `MAXerr` position. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "choicel_cons_NONE"]
theorem pegEval_choicelCml_cons_fail {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) (fl : Locs) (fe : ε) :
    PegEval G (i0, choicelCml (h :: t)) (.failure fl fe) ↔
      ∃ fl1 fe1 fl2 fe2, PegEval G (i0, h) (.failure fl1 fe1) ∧
        PegEval G (i0, choicelCml t) (.failure fl2 fe2) ∧
        (.failure fl fe : PegResult (List (α × Locs)) (List δ) ε) =
          (fun p => .failure p.1 p.2) (maxErr (fl1, fe1) (fl2, fe2)) := by
  rw [choicelCml, peg_eval_choice]
  constructor
  · rintro (⟨sr, hsr, his, hx⟩ | ⟨i, r, eo, fl1, fe1, h1, h2, hx⟩ |
      ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩)
    · cases sr with
      | success i r eo => simp [resultmap, sumID] at hx
      | failure fl' fe' => simp [isSuccess] at his
    · simp at hx
    · exact ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩
  · rintro ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩
    refine Or.inr (Or.inr ⟨fl1, fe1, fl2, fe2, h1, h2, ?_⟩)
    rw [hx]

/-! ## The stop sets

HOL's `token set` is a `token -> bool` predicate, so `UNIV`/`DIFF`/`DELETE` are
`Set.univ`/`Set.diff`/`Set.diff` with a singleton, `{TyvarT s | T}` and the other
`T`-comprehensions are the ranges of the token constructors, and `firstSet` is
the reviewed `Flapjack.Misc.Grammar.firstSet` over the newly ported `cmlG`. -/

/-- Original `nestoppers_def` (`pegCompleteScript.sml:739`): the tokens that
    start none of the operator or base productions. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nestoppers_def"]
noncomputable def nestoppers : Set Token :=
  Set.univ \ ({.andalsoT, .arrowT, .barT, .colonT, .handleT, .orelseT,
      .alphaT (ofString "before")} ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nCompOps)] ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)] ∪
    Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])

/-- Original `stoppers_def` (`pegCompleteScript.sml:751`): for each nonterminal,
    the tokens that cannot follow it, as a set difference from `UNIV` (or from
    `nestoppers`). HOL's catch-all clause `stoppers _ = UNIV` is kept last. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "stoppers_def"]
noncomputable def stoppers : Nonterminal → Set Token
  | .nAndFDecls => nestoppers \ {.andT}
  | .nDconstructor =>
    Set.univ \ ({.starT, .ofT, .arrowT, .lparT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)] ∪
      Set.range Token.tyvarT)
  | .nDecl =>
    nestoppers \ ({.barT, .starT, .andT, .ofT} ∪ Set.range Token.tyvarT)
  | .nDecls =>
    nestoppers \ ({.barT, .starT, .andT, .semicolonT, .funT, .valT, .datatypeT,
      .ofT, .exceptionT, .typeT, .localT, .structureT} ∪ Set.range Token.tyvarT)
  | .nDType =>
    Set.univ \ Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)]
  | .nDtypeCons =>
    Set.univ \ ({.arrowT, .barT, .starT, .ofT, .lparT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)] ∪
      Set.range Token.tyvarT)
  | .nDtypeDecl =>
    Set.univ \ ({.arrowT, .barT, .starT, .ofT, .lparT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)] ∪
      Set.range Token.tyvarT)
  | .nDtypeDecls =>
    Set.univ \ ({.andT, .arrowT, .barT, .starT, .ofT, .lparT} ∪
      Set.range Token.tyvarT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nE => nestoppers
  | .nEadd =>
    Set.univ \ (Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)])
  | .nEapp =>
    Set.univ \ Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)]
  | .nEbefore =>
    Set.univ \ ({.alphaT (ofString "before")} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nCompOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)])
  | .nEcomp =>
    Set.univ \ (Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nCompOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)])
  | .nEhandle => nestoppers
  | .nElist1 => nestoppers \ {.commaT}
  | .nElist2 => nestoppers \ {.commaT}
  | .nElistop =>
    Set.univ \ (Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)])
  | .nElogicAND =>
    Set.univ \ ({.andalsoT, .colonT, .arrowT, .alphaT (ofString "before")} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nCompOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nElogicOR =>
    Set.univ \ ({.andalsoT, .colonT, .arrowT, .orelseT, .alphaT (ofString "before")} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nCompOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nEmult =>
    Set.univ \ (Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)])
  | .nErel =>
    Set.univ \ (Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)])
  | .nEseq => nestoppers \ {.semicolonT}
  | .nEtyped =>
    Set.univ \ ({.colonT, .arrowT, .alphaT (ofString "before")} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nCompOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nListOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nRelOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nMultOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nAddOps)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nEbase)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nFDecl => nestoppers
  | .nLetDec => nestoppers \ {.andT}
  | .nLetDecs => nestoppers \ {.andT, .funT, .valT, .semicolonT}
  | .nNonETopLevelDecs => ∅
  | .nOptTypEqn =>
    Set.univ \ ({.arrowT, .starT, .equalsT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nPcons =>
    Set.univ \ ({.lparT, .underbarT, .lbrackT, .symbolT (ofString "::"), .opT} ∪
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nV)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nConstructorName)])
  | .nPas =>
    Set.univ \ ({.lparT, .underbarT, .lbrackT, .symbolT (ofString "::"), .asT, .opT} ∪
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nV)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nConstructorName)])
  | .nPConApp =>
    Set.univ \ ({.lparT, .underbarT, .lbrackT, .opT} ∪
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nV)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nConstructorName)])
  | .nPapp =>
    Set.univ \ ({.lparT, .underbarT, .lbrackT, .opT} ∪
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nV)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nConstructorName)])
  | .nPattern =>
    Set.univ \ ({.lparT, .underbarT, .lbrackT, .colonT, .arrowT, .starT, .asT, .opT} ∪
      Set.range Token.alphaT ∪ Set.range Token.symbolT ∪
      Set.range (fun p : Path × MlString => Token.longidT p.1 p.2) ∪
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nV)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nConstructorName)])
  | .nPatternList =>
    Set.univ \ ({.commaT, .lparT, .underbarT, .lbrackT, .colonT, .arrowT, .starT,
        .asT, .opT} ∪
      Set.range Token.alphaT ∪ Set.range Token.symbolT ∪
      Set.range (fun p : Path × MlString => Token.longidT p.1 p.2) ∪
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nV)] ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nConstructorName)])
  | .nPbaseList1 =>
    Set.univ \ Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nPbase)]
  | .nPE => nestoppers
  | .nPEs => nestoppers
  | .nPEsfx => nestoppers
  | .nPType =>
    Set.univ \ ({.starT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nSpecLine =>
    Set.univ \ ({.arrowT, .andT, .barT, .starT, .ofT, .equalsT, .lparT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)] ∪
      Set.range Token.tyvarT)
  | .nSpecLineList =>
    Set.univ \ ({.valT, .datatypeT, .typeT, .exceptionT, .semicolonT,
        .arrowT, .andT, .barT, .starT, .ofT, .equalsT, .lparT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)] ∪
      Set.range Token.tyvarT)
  | .nTbaseList =>
    Set.univ \ ({.lparT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)] ∪
      Set.range Token.tyvarT)
  | .nTopLevelDecs => ∅
  | .nType =>
    Set.univ \ ({.arrowT, .starT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nTypeAbbrevDec =>
    Set.univ \ ({.arrowT, .starT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nTypeDec =>
    Set.univ \ ({.andT, .arrowT, .starT, .barT, .ofT, .lparT} ∪
      Set.range Token.tyvarT ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nTypeList1 =>
    Set.univ \ ({.commaT, .arrowT, .starT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nTypeList2 =>
    Set.univ \ ({.commaT, .arrowT, .starT} ∪
      Flapjack.Misc.Grammar.firstSet cmlG [.nt (mkNT .nTyOp)])
  | .nTyVarList => ({.rparT} : Set Token)
  | .nOptionalSignatureAscription => Set.univ \ {.sealT}
  | _ => Set.univ

/-! ## Input monotonicity

The `*_input_monotone` laws say a successful (or failing) parse of a
nonterminal is preserved when extra tokens are appended to the remaining input.
They are stated over `cmlPEG` and read its rule table with the same
`HolFiniteMapExact.lookup_updateListEq` recipe as the tagged `cmlPEG`. -/

/-- Original `nUQConstructorName_input_monotone` (`pegCompleteScript.sml:1008`):
    a successful `nUQConstructorName` parse survives appending to the rest of
    the input. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "nUQConstructorName_input_monotone"]
theorem nUQConstructorName_input_monotone
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar))
    (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nUQConstructorName) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nUQConstructorName) id)
      (.success (i ++ sfx) r eo) := by
  rw [peg_eval_NT_SOME] at h ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nUQConstructorName) =
      some (pegUQConstructorName (ε := List HolChar)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hrule, ?_⟩
  simp only [pegUQConstructorName] at hpe ⊢
  rw [peg_eval_tok_SOME] at hpe ⊢
  obtain ⟨tk, l, hP, hi0, hr0, heo⟩ := hpe
  refine ⟨tk, l, hP, ?_, hr0, heo⟩
  rw [hi0]
  simp

/-- Original `peg_eval_NT_NONE` (`pegCompleteScript.sml:1030`): a failing
    `cmlPEG` nonterminal evaluation is a failing evaluation of its rule. HOL
    derives it by `SIMP_CONV` from `peg_eval_cases`; the
    `mkNT n ∈ FDOM cmlPEG.rules` conjunct and the applied rule
    `cmlPEG.rules⟨mkNT n⟩` are the same existential-lookup rendering that the
    tagged `peg_eval_NT` uses. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_NT_NONE"]
theorem peg_eval_NT_NONE (i0 : List (Token × Locs)) (n : Nonterminal) (fl : Locs)
    (fe : List HolChar) :
    PegEval cmlPEG (i0, .nt (mkNT n) id) (.failure fl fe) ↔
      ∃ rule, cmlPEG.rules.lookup (mkNT n) = some rule ∧
        PegEval cmlPEG (i0, rule) (.failure fl fe) := by
  rw [peg_eval_NT]
  constructor
  · rintro ⟨r0, hr, rule, hlook, hpe⟩
    cases r0 with
    | success i' r' eo => simp [resultmap] at hr
    | failure fl' fe' =>
      simp only [resultmap, PegResult.failure.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rule, hlook, hpe⟩
  · rintro ⟨rule, hlook, hpe⟩
    exact ⟨.failure fl fe, rfl, rule, hlook, hpe⟩

/-- Original `nUQTyOp_input_monotone` (`pegCompleteScript.sml:1078`): a
    successful `nUQTyOp` parse survives appending to the rest of the input. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nUQTyOp_input_monotone"]
theorem nUQTyOp_input_monotone
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nUQTyOp) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nUQTyOp) id) (.success (i ++ sfx) r eo) := by
  rw [peg_eval_NT_SOME] at h ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nUQTyOp) =
      some (pegfCml (.tok isAlphaSym mktokLf) (bindNT .nUQTyOp)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hrule, ?_⟩
  rw [pegfCml, peg_eval_seq_SOME] at hpe ⊢
  obtain ⟨i1, r1, r2, eo1, h1, h2, hr0⟩ := hpe
  rw [peg_eval_tok_SOME] at h1
  obtain ⟨tk, l, hP, hi0, hr1, heo1⟩ := h1
  cases h2 with
  | empty s c =>
    refine ⟨i ++ sfx, r1, [], eo1, ?_, ?_, ?_⟩
    · rw [hi0, hr1, heo1]
      simp only [List.cons_append]
      exact PegEval.tokSuccess (tk, l) (i ++ sfx) _ _ hP
    · exact PegEval.empty (i ++ sfx) []
    · simpa using hr0

/-- A failing `nUQTyOp` parse on a non-empty input fails at its head token, so
    appending to the rest of the input preserves the failure. HOL's
    `nTyOp_input_monotone` needs this for the `isLongidT` alternative of the
    ordered choice: the `nUQTyOp` alternative must keep failing on the extended
    input. -/
private theorem nUQTyOp_failure_append (h : Token) (l : Locs)
    (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG ((h, l) :: t, .nt (mkNT .nUQTyOp) id) (.failure fl fe)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), .nt (mkNT .nUQTyOp) id) (.failure fl fe) := by
  rw [peg_eval_NT_NONE] at hf ⊢
  obtain ⟨rule, hlook, hpe⟩ := hf
  have hrule : cmlPEG.rules.lookup (mkNT .nUQTyOp) =
      some (pegfCml (.tok isAlphaSym mktokLf) (bindNT .nUQTyOp)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨_, hrule, ?_⟩
  rw [pegfCml, peg_eval_seq_NONE] at hpe ⊢
  rcases hpe with htok | ⟨i, r, eo, _, hempty⟩
  · rw [peg_eval_tok_NONE] at htok
    rcases htok with ⟨h', t', hi, hfl, hfe, hP⟩ | ⟨hi, _, _⟩
    · refine Or.inl ?_
      obtain ⟨hp, rfl⟩ := (List.cons.injEq ..).mp hi
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp hp
      rw [peg_eval_tok_NONE]
      exact Or.inl ⟨h', t ++ sfx, rfl, hfl, hfe, hP⟩
    · simp at hi
  · cases hempty

/-- A failing bare-token rule on a non-empty input fails at its head token, so
    appending to the rest of the input preserves the failure. -/
private theorem ntTok_failure_append (n : Nonterminal) (P : Token → Bool)
    (g : Token × Locs → List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (hlook : cmlPEG.rules.lookup (mkNT n) = some (.tok P g))
    (h : Token) (l : Locs) (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG ((h, l) :: t, .nt (mkNT n) id) (.failure fl fe)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), .nt (mkNT n) id) (.failure fl fe) := by
  rw [peg_eval_NT_NONE] at hf
  obtain ⟨rule, hlk, hpe⟩ := hf
  rw [hlook] at hlk
  obtain rfl := Option.some.inj hlk
  rw [peg_eval_tok_NONE] at hpe
  rcases hpe with ⟨h', t', hi, hfl, hfe, hP⟩ | ⟨hi, _, _⟩
  · obtain ⟨hp, rfl⟩ := (List.cons.injEq ..).mp hi
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp hp
    subst hfl
    subst hfe
    rw [peg_eval_NT_NONE]
    refine ⟨_, hlook, ?_⟩
    exact PegEval.tokFailureF h' (t ++ sfx) P g hP
  · simp at hi

/-- A failing `pegf (tok …)` rule on a non-empty input fails at its head token,
    so appending to the rest of the input preserves the failure. -/
private theorem ntPegfCmlTok_failure_append (n : Nonterminal) (P : Token → Bool)
    (g : Token × Locs → List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
      List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (hlook : cmlPEG.rules.lookup (mkNT n) = some (pegfCml (.tok P g) f))
    (h : Token) (l : Locs) (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG ((h, l) :: t, .nt (mkNT n) id) (.failure fl fe)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), .nt (mkNT n) id) (.failure fl fe) := by
  rw [peg_eval_NT_NONE] at hf
  obtain ⟨rule, hlk, hpe⟩ := hf
  rw [hlook] at hlk
  obtain rfl := Option.some.inj hlk
  rw [pegfCml, peg_eval_seq_NONE] at hpe
  rcases hpe with htok | ⟨i, r, eo, _, hempty⟩
  · rw [peg_eval_tok_NONE] at htok
    rcases htok with ⟨h', t', hi, hfl, hfe, hP⟩ | ⟨hi, _, _⟩
    · obtain ⟨hp, rfl⟩ := (List.cons.injEq ..).mp hi
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp hp
      subst hfl
      subst hfe
      rw [peg_eval_NT_NONE]
      refine ⟨_, hlook, ?_⟩
      rw [pegfCml]
      exact PegEval.seqFail1 _ _ _ _ _ _ (PegEval.tokFailureF h' (t ++ sfx) P g hP)
    · simp at hi
  · cases hempty

/-- A failing `pegf (pnt m) f` rule on a non-empty input fails at its head token
    when `m`'s own rule is a bare token test, so appending to the rest of the
    input preserves the failure. -/
private theorem ntPegfCmlNtTok_failure_append (m : Nonterminal) (P : Token → Bool)
    (g : Token × Locs → List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
      List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (hlookM : cmlPEG.rules.lookup (mkNT m) = some (.tok P g))
    (h : Token) (l : Locs) (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG ((h, l) :: t, pegfCml (pnt m) f) (.failure fl fe)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), pegfCml (pnt m) f) (.failure fl fe) := by
  rw [pegfCml, peg_eval_seq_NONE] at hf ⊢
  rcases hf with hnt | ⟨i, r, eo, _, hempty⟩
  · exact Or.inl (ntTok_failure_append m P g hlookM h l t fl fe sfx hnt)
  · cases hempty

/-- The parse-tree carrier of `cmlPEG`. -/
private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs

/-- The symbol carrier of `cmlPEG`. -/
private abbrev PSym := PegSym Token Nonterminal (List PT) (List HolChar)

/-- The `cmlPEG` symbols whose failure on a non-empty input is decided by its
    head token: a bare token test, `pegf` around one, or `pegf` around a
    nonterminal whose own rule is a bare token test. -/
private inductive HeadTok : PSym → Prop where
  | tok (P : Token → Bool) (g : Token × Locs → List PT) : HeadTok (.tok P g)
  | pegf (P : Token → Bool) (g : Token × Locs → List PT) (f : List PT → List PT) :
      HeadTok (pegfCml (.tok P g) f)
  | pegfNt (m : Nonterminal) (P : Token → Bool) (g : Token × Locs → List PT)
      (f : List PT → List PT)
      (hlookM : cmlPEG.rules.lookup (mkNT m) = some (.tok P g)) :
      HeadTok (pegfCml (pnt m) f)

/-- A failing token test on a non-empty input fails at its head token. -/
private theorem tok_failure_facts (P : Token → Bool) (g : Token × Locs → List PT)
    (h : Token) (l : Locs) (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (hf : PegEval cmlPEG ((h, l) :: t, .tok P g) (.failure fl fe)) :
    fl = l ∧ fe = cmlPEG.tokFalse ∧ P h = false := by
  rw [peg_eval_tok_NONE] at hf
  rcases hf with ⟨h', t', hi, hfl, hfe, hP⟩ | ⟨hi, _, _⟩
  · obtain ⟨hp, rfl⟩ := (List.cons.injEq ..).mp hi
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp hp
    exact ⟨hfl, hfe, hP⟩
  · simp at hi

/-- The same facts for every head-token symbol. -/
private theorem headTok_facts (s : PSym) (hs : HeadTok s) (h : Token) (l : Locs)
    (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (hf : PegEval cmlPEG ((h, l) :: t, s) (.failure fl fe)) :
    fl = l ∧ fe = cmlPEG.tokFalse := by
  cases hs with
  | tok P g =>
    obtain ⟨hfl, hfe, _⟩ := tok_failure_facts P g h l t fl fe hf
    exact ⟨hfl, hfe⟩
  | pegf P g f =>
    rw [pegfCml, peg_eval_seq_NONE] at hf
    rcases hf with htok | ⟨i, r, eo, _, hempty⟩
    · obtain ⟨hfl, hfe, _⟩ := tok_failure_facts P g h l t fl fe htok
      exact ⟨hfl, hfe⟩
    · cases hempty
  | pegfNt m P g f hlookM =>
    rw [pegfCml, peg_eval_seq_NONE] at hf
    rcases hf with hnt | ⟨i, r, eo, _, hempty⟩
    · simp only [pnt] at hnt
      rw [peg_eval_NT_NONE] at hnt
      obtain ⟨rule, hlk, hpe⟩ := hnt
      rw [hlookM] at hlk
      obtain rfl := Option.some.inj hlk
      obtain ⟨hfl, hfe, _⟩ := tok_failure_facts P g h l t fl fe hpe
      exact ⟨hfl, hfe⟩
    · cases hempty

/-- A head-token failure at the head position survives appending to the rest of
    the input. -/
private theorem headTok_failure_append (s : PSym) (hs : HeadTok s) (h : Token)
    (l : Locs) (t : List (Token × Locs)) (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG ((h, l) :: t, s) (.failure l cmlPEG.tokFalse)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), s) (.failure l cmlPEG.tokFalse) := by
  cases hs with
  | tok P g =>
    obtain ⟨_, _, hP⟩ := tok_failure_facts P g h l t l cmlPEG.tokFalse hf
    exact PegEval.tokFailureF (h, l) (t ++ sfx) P g hP
  | pegf P g f =>
    rw [pegfCml, peg_eval_seq_NONE] at hf
    rcases hf with htok | ⟨i, r, eo, _, hempty⟩
    · obtain ⟨_, _, hP⟩ := tok_failure_facts P g h l t l cmlPEG.tokFalse htok
      rw [pegfCml]
      exact PegEval.seqFail1 _ _ _ _ _ _ (PegEval.tokFailureF (h, l) (t ++ sfx) P g hP)
    · cases hempty
  | pegfNt m P g f hlookM =>
    rw [pegfCml, peg_eval_seq_NONE] at hf
    rcases hf with hnt | ⟨i, r, eo, _, hempty⟩
    · rw [pegfCml]
      refine PegEval.seqFail1 _ _ _ _ _ _ ?_
      exact ntTok_failure_append m P g hlookM h l t l cmlPEG.tokFalse sfx hnt
    · cases hempty

/-- A failing ordered choice whose members are all head-token forms fails at the
    head position, so appending to the rest of the input preserves the failure.
    Every member fails at the same location, so the `maxErr` fold picks the same
    error, and the trailing `not (empty []) []` fails at the same `sloc`. -/
private theorem choicelHeadTok_failure_append (syms : List PSym)
    (hall : ∀ s ∈ syms, HeadTok s) (h : Token) (l : Locs)
    (t : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG ((h, l) :: t, choicelCml syms) (.failure fl fe)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), choicelCml syms) (.failure fl fe) := by
  induction syms generalizing h l t fl fe sfx with
  | nil =>
    simp only [choicelCml] at hf ⊢
    cases hf with
    | notFailure e s r c hpe his =>
      cases hpe with
      | empty s' c' =>
        exact PegEval.notFailure (.empty []) ((h, l) :: (t ++ sfx))
          (.success ((h, l) :: (t ++ sfx)) [] none) [] (PegEval.empty _ []) rfl
  | cons s rest ih =>
    simp only [choicelCml] at hf ⊢
    cases hf with
    | choiceFail e1 e2 s0 f fl1 fe1 fl2 fe2 h1 h2 =>
      have hs : HeadTok s := hall s (by simp)
      have hall' : ∀ x ∈ rest, HeadTok x := fun x hx => hall x (by simp [hx])
      obtain ⟨hfl1, hfe1⟩ := headTok_facts s hs h l t fl1 fe1 h1
      have h1' : PegEval cmlPEG ((h, l) :: (t ++ sfx), s) (.failure fl1 fe1) := by
        rw [hfl1, hfe1] at h1 ⊢
        exact headTok_failure_append s hs h l t sfx h1
      have h2' := ih hall' h l t fl2 fe2 sfx h2
      exact PegEval.choiceFail s (choicelCml rest) ((h, l) :: (t ++ sfx)) sumID
        fl1 fe1 fl2 fe2 h1' h2'

/-- A successful bare-token rule on its input gives a successful parse on the
    extended input. -/
private theorem ntTok_success_append (m : Nonterminal) (P : Token → Bool)
    (g : Token × Locs → List PT)
    (hlookM : cmlPEG.rules.lookup (mkNT m) = some (.tok P g))
    (i0 : List (Token × Locs)) (i : List (Token × Locs)) (r : List PT)
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG (i0, .nt (mkNT m) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT m) id) (.success (i ++ sfx) r eo) := by
  rw [peg_eval_NT_SOME] at hf ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := hf
  rw [hlookM] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hlookM, ?_⟩
  rw [peg_eval_tok_SOME] at hpe
  obtain ⟨tk, l, hP, hi, hr1, heo1⟩ := hpe
  rw [hi, List.cons_append, hr1, heo1]
  exact PegEval.tokSuccess (tk, l) (i ++ sfx) P g hP

/-- A successful head-token symbol on its input gives a successful parse on the
    extended input. -/
private theorem headTok_success_append (s : PSym) (hs : HeadTok s)
    (s0 : List (Token × Locs)) (i : List (Token × Locs)) (r : List PT)
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG (s0, s) (.success i r eo)) :
    PegEval cmlPEG (s0 ++ sfx, s) (.success (i ++ sfx) r eo) := by
  cases hs with
  | tok P g =>
    rw [peg_eval_tok_SOME] at hf
    obtain ⟨tk, l, hP, hi, hr1, heo1⟩ := hf
    rw [hi, List.cons_append, hr1, heo1]
    exact PegEval.tokSuccess (tk, l) (i ++ sfx) P g hP
  | pegf P g f =>
    rw [pegfCml, peg_eval_seq_SOME] at hf
    obtain ⟨i1, r1, r2, eo1, h1, h2, hr⟩ := hf
    rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l, hP, hi, hr1, heo1⟩ := h1
    cases h2 with
    | empty s' c' =>
      rw [pegfCml, peg_eval_seq_SOME]
      refine ⟨i ++ sfx, r1, [], eo1, ?_, PegEval.empty (i ++ sfx) [], ?_⟩
      · rw [hi, List.cons_append, hr1, heo1]
        exact PegEval.tokSuccess (tk, l) (i ++ sfx) P g hP
      · exact hr
  | pegfNt m P g f hlookM =>
    rw [pegfCml, peg_eval_seq_SOME] at hf
    obtain ⟨i1, r1, r2, eo1, h1, h2, hr⟩ := hf
    cases h2 with
    | empty s' c' =>
      rw [pegfCml, peg_eval_seq_SOME]
      refine ⟨i ++ sfx, r1, [], eo1, ?_, PegEval.empty (i ++ sfx) [], ?_⟩
      · exact ntTok_success_append m P g hlookM s0 i r1 eo1 sfx (by simpa [pnt] using h1)
      · exact hr

/-- A successful head-token symbol consumes a non-empty input. -/
private theorem headTok_success_cons (s : PSym) (hs : HeadTok s)
    (s0 : List (Token × Locs)) (i : List (Token × Locs)) (r : List PT)
    (eo : Option (Locs × List HolChar))
    (hf : PegEval cmlPEG (s0, s) (.success i r eo)) :
    ∃ h l t, s0 = (h, l) :: t := by
  cases hs with
  | tok P g =>
    rw [peg_eval_tok_SOME] at hf
    obtain ⟨tk, l, _, hi, _, _⟩ := hf
    exact ⟨tk, l, i, hi⟩
  | pegf P g f =>
    rw [pegfCml, peg_eval_seq_SOME] at hf
    obtain ⟨i1, r1, r2, eo1, h1, _, _⟩ := hf
    rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l, _, hi, _, _⟩ := h1
    exact ⟨tk, l, i1, hi⟩
  | pegfNt m P g f hlookM =>
    rw [pegfCml, peg_eval_seq_SOME] at hf
    obtain ⟨i1, r1, r2, eo1, h1, _, _⟩ := hf
    simp only [pnt] at h1
    rw [peg_eval_NT_SOME] at h1
    obtain ⟨r0, rule, hr0, hlk, hpe⟩ := h1
    rw [hlookM] at hlk
    obtain rfl := Option.some.inj hlk
    rw [peg_eval_tok_SOME] at hpe
    obtain ⟨tk, l, _, hi, _, _⟩ := hpe
    exact ⟨tk, l, i1, hi⟩

/-- A successful ordered choice of head-token forms consumes a non-empty
    input. -/
private theorem choicelHeadTok_success_cons (syms : List PSym)
    (hall : ∀ s ∈ syms, HeadTok s) (s0 : List (Token × Locs))
    (i : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (hf : PegEval cmlPEG (s0, choicelCml syms) (.success i r eo)) :
    ∃ h l t, s0 = (h, l) :: t := by
  induction syms generalizing s0 i r eo with
  | nil =>
    simp only [choicelCml] at hf
    cases hf with
    | notSuccess e s c fr hpe his =>
      cases hpe with
      | empty s' c' =>
        simp [isFailure] at his
  | cons s rest ih =>
    simp only [choicelCml] at hf
    cases hf with
    | choiceSuccess1 _ _ _ _ _ _ _ h1 =>
      exact headTok_success_cons s (hall s (by simp)) s0 i _ _ h1
    | choiceSuccess2 _ _ _ _ r' eo' _ _ _ h1 h2 =>
      exact ih (fun x hx => hall x (by simp [hx])) s0 i r' eo' h2

/-- A successful ordered choice of head-token forms on its input gives a
    successful parse on the extended input. -/
private theorem choicelHeadTok_success_append (syms : List PSym)
    (hall : ∀ s ∈ syms, HeadTok s) (s0 : List (Token × Locs))
    (i : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (sfx : List (Token × Locs))
    (hf : PegEval cmlPEG (s0, choicelCml syms) (.success i r eo)) :
    PegEval cmlPEG (s0 ++ sfx, choicelCml syms) (.success (i ++ sfx) r eo) := by
  induction syms generalizing s0 i r eo sfx with
  | nil =>
    simp only [choicelCml] at hf
    cases hf with
    | notSuccess e s c fr hpe his =>
      cases hpe with
      | empty s' c' =>
        simp [isFailure] at his
  | cons s rest ih =>
    simp only [choicelCml] at hf ⊢
    cases hf with
    | choiceSuccess1 _ _ _ _ _ _ _ h1 =>
      apply PegEval.choiceSuccess1
      exact headTok_success_append s (hall s (by simp)) s0 i _ _ sfx h1
    | choiceSuccess2 _ _ _ _ r' eo' _ fl fe h1 h2 =>
      have hs : HeadTok s := hall s (by simp)
      have hall' : ∀ x ∈ rest, HeadTok x := fun x hx => hall x (by simp [hx])
      obtain ⟨hh, ll, tt, rfl⟩ := choicelHeadTok_success_cons rest hall' s0 i r' eo' h2
      obtain ⟨hfl, hfe⟩ := headTok_facts s hs hh ll tt fl fe h1
      have h1' : PegEval cmlPEG ((hh, ll) :: (tt ++ sfx), s) (.failure fl fe) := by
        rw [hfl, hfe] at h1 ⊢
        exact headTok_failure_append s hs hh ll tt sfx h1
      have h2' := ih hall' ((hh, ll) :: tt) i r' eo' sfx h2
      exact PegEval.choiceSuccess2 s (choicelCml rest) ((hh, ll) :: (tt ++ sfx))
        (i ++ sfx) r' eo' sumID fl fe h1' h2'

/-- Original `nTyOp_input_monotone` (`pegCompleteScript.sml:1088`): a successful
    `nTyOp` parse survives appending to the rest of the input. HOL proves it with
    `choicel_cons`, the first alternative through the `nUQTyOp` determinism
    corollary and the second by `Cases_on tk`. Here the ordered choice is walked
    with the `PegEval.choice*` constructors: the `nUQTyOp` alternative reuses
    `nUQTyOp_input_monotone`, and in the token alternative its failure is kept by
    `nUQTyOp_failure_append` because the accepted head token is not an
    `isAlphaSym` token. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nTyOp_input_monotone"]
theorem nTyOp_input_monotone
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nTyOp) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id) (.success (i ++ sfx) r eo) := by
  rw [peg_eval_NT_SOME] at h ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nTyOp) =
      some (pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT mktokLf])
        (bindNT .nTyOp)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hrule, ?_⟩
  rw [pegfCml, peg_eval_seq_SOME] at hpe ⊢
  obtain ⟨i1, r1, r2, eo1, h1, h2, hr0⟩ := hpe
  cases h2 with
  | empty s c =>
    refine ⟨i ++ sfx, r1, [], eo1, ?_, PegEval.empty (i ++ sfx) [], ?_⟩
    · simp only [choicelCml] at h1 ⊢
      cases h1 with
      | choiceSuccess1 _ _ _ _ _ _ _ hnt =>
        apply PegEval.choiceSuccess1
        simpa [pnt] using nUQTyOp_input_monotone i0 i _ _ sfx hnt
      | choiceSuccess2 _ _ _ _ _ _ _ fl fe hfail htail =>
        cases htail with
        | choiceSuccess1 _ _ _ _ _ _ _ htok =>
          rw [peg_eval_tok_SOME] at htok
          obtain ⟨tk, l, hP, hi0, rfl, rfl⟩ := htok
          obtain rfl := hi0
          apply PegEval.choiceSuccess2
          · exact nUQTyOp_failure_append tk l i fl fe sfx (by simpa [pnt] using hfail)
          · apply PegEval.choiceSuccess1
            exact PegEval.tokSuccess (tk, l) (i ++ sfx) isLongidT mktokLf hP
        | choiceSuccess2 _ _ _ _ _ _ _ _ _ _ hnot =>
          cases hnot with
          | notSuccess e s c fr hpe' his =>
            cases hpe'
            simp [isFailure] at his
    · simpa using hr0

/-- Original `nUQTyOp_input_monotone'` (`pegCompleteScript.sml:1085`): HOL's
    `MATCH_MP peg_det` corollary of `nUQTyOp_input_monotone`, giving the
    determinism form of the monotone evaluation. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nUQTyOp_input_monotone'"]
theorem nUQTyOp_input_monotone' (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nUQTyOp) id) (.success i r eo)) :
    ∀ sr', PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nUQTyOp) id) sr' ↔
      sr' = .success (i ++ sfx) r eo :=
  (peg_deterministic cmlPEG).1 _ _ _ (nUQTyOp_input_monotone i0 i r eo sfx h)

/-- Original `nTyOp_input_monotone'` (`pegCompleteScript.sml:1102`): HOL's
    `MATCH_MP peg_det` corollary of `nTyOp_input_monotone`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nTyOp_input_monotone'"]
theorem nTyOp_input_monotone' (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nTyOp) id) (.success i r eo)) :
    ∀ sr', PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id) sr' ↔
      sr' = .success (i ++ sfx) r eo :=
  (peg_deterministic cmlPEG).1 _ _ _ (nTyOp_input_monotone i0 i r eo sfx h)

/-- A failing `nTyOp` parse on a non-empty input keeps failing when the rest of
    the input is extended.  HOL needs this case inside `nTyOplist_input_monotone`
    and expands the rule inline; it is factored out here because both
    alternatives of `nTyOp`'s ordered choice are decided by the head token. -/
theorem nTyOp_failure_append (h : Token) (l : Locs) (t : List (Token × Locs))
    (sfx : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (hf : PegEval cmlPEG ((h, l) :: t, .nt (mkNT .nTyOp) id) (.failure fl fe)) :
    PegEval cmlPEG ((h, l) :: (t ++ sfx), .nt (mkNT .nTyOp) id) (.failure fl fe) := by
  rw [peg_eval_NT_NONE] at hf ⊢
  obtain ⟨rule, hlk, hpe⟩ := hf
  have hrule : cmlPEG.rules.lookup (mkNT .nTyOp) =
      some (pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT mktokLf])
        (bindNT .nTyOp)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlk
  obtain rfl := Option.some.inj hlk
  refine ⟨_, hrule, ?_⟩
  rw [pegfCml, peg_eval_seq_NONE] at hpe ⊢
  rcases hpe with hch | ⟨i, r, eo, _, hempty⟩
  · refine Or.inl ?_
    cases hch with
    | choiceFail e1 e2 s0 f fl1 fe1 fl2 fe2 h1 h2 =>
      refine PegEval.choiceFail _ _ _ _ _ _ _ _ ?_ ?_
      · exact nUQTyOp_failure_append h l t fl1 fe1 sfx (by simpa [pnt] using h1)
      · exact choicelHeadTok_failure_append [.tok isLongidT mktokLf]
          (fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            subst hs
            exact HeadTok.tok isLongidT mktokLf)
          h l t fl2 fe2 sfx h2
  · cases hempty

/-- Original `nConstructorName_NONE_input_monotone` (`pegCompleteScript.sml:1034`):
    a failing `nConstructorName` parse on a non-empty input keeps failing when
    the rest of the input is extended. HOL expands the failure through
    `choicel_cons_NONE` and the rule tables; here the ordered choice is the
    reviewed `choicelHeadTok_failure_append` over head-token alternatives. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "nConstructorName_NONE_input_monotone"]
theorem nConstructorName_NONE_input_monotone (tk : Token) (l : Locs)
    (i : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (sfx : List (Token × Locs))
    (h : PegEval cmlPEG ((tk, l) :: i, .nt (mkNT .nConstructorName) id) (.failure fl fe)) :
    PegEval cmlPEG ((tk, l) :: (i ++ sfx), .nt (mkNT .nConstructorName) id)
      (.failure fl fe) := by
  have hlookN : cmlPEG.rules.lookup (mkNT .nUQConstructorName) =
      some (.tok (fun t => (destAlphaT t).bind (fun s =>
          if s ≠ ofString "" ∧ isUpperChar (strsub s 0) then some () else none) = some ())
        (fun t => bindNT .nUQConstructorName (mktokLf t))) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [peg_eval_NT_NONE] at h ⊢
  obtain ⟨rule, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nConstructorName) =
      some (choicelCml [
        pegfCml (pnt .nUQConstructorName) (bindNT .nConstructorName),
        .tok (fun t => (destLongidT t).bind (fun p =>
            if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
              isUpperChar (strsub p.2 0) then some () else none) = some ())
          (fun t => bindNT .nConstructorName (mktokLf t))]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨_, hrule, ?_⟩
  exact choicelHeadTok_failure_append [_, _] (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact HeadTok.pegfNt .nUQConstructorName _ _ _ hlookN
      · exact HeadTok.tok _ _) tk l i fl fe sfx hpe

/-- Original `nV_NONE_input_monotone` (`pegCompleteScript.sml:1060`): a failing
    `nV` parse on a non-empty input keeps failing when the rest of the input is
    extended. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nV_NONE_input_monotone"]
theorem nV_NONE_input_monotone (tk : Token) (l : Locs) (i0 : List (Token × Locs))
    (fl : Locs) (fe : List HolChar) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG ((tk, l) :: i0, .nt (mkNT .nV) id) (.failure fl fe)) :
    PegEval cmlPEG ((tk, l) :: (i0 ++ sfx), .nt (mkNT .nV) id) (.failure fl fe) := by
  rw [peg_eval_NT_NONE] at h ⊢
  obtain ⟨rule, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nV) = some pegV := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨_, hrule, ?_⟩
  rw [pegV] at hpe ⊢
  exact choicelHeadTok_failure_append [_, _] (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact HeadTok.tok _ _
      · exact HeadTok.pegf _ _ _) tk l i0 fl fe sfx hpe

/-- Original `nConstructorName_input_monotone` (`pegCompleteScript.sml:1017`): a
    successful `nConstructorName` parse survives appending to the rest of the
    input. HOL's `choicel_cons` proof keeps the failing `nUQConstructorName`
    alternative with `peg_eval_NT`/`cmlpeg_rules_applied`; here that is the
    private `ntTok_failure_append` (its rule is a bare token test). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nConstructorName_input_monotone"]
theorem nConstructorName_input_monotone
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nConstructorName) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nConstructorName) id)
      (.success (i ++ sfx) r eo) := by
  have hlookN : cmlPEG.rules.lookup (mkNT .nUQConstructorName) =
      some (.tok (fun t => (destAlphaT t).bind (fun s =>
          if s ≠ ofString "" ∧ isUpperChar (strsub s 0) then some () else none) = some ())
        (fun t => bindNT .nUQConstructorName (mktokLf t))) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [peg_eval_NT_SOME] at h ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nConstructorName) =
      some (choicelCml [
        pegfCml (pnt .nUQConstructorName) (bindNT .nConstructorName),
        .tok (fun t => (destLongidT t).bind (fun p =>
            if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
              isUpperChar (strsub p.2 0) then some () else none) = some ())
          (fun t => bindNT .nConstructorName (mktokLf t))]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hrule, ?_⟩
  simp only [choicelCml] at hpe ⊢
  cases hpe with
  | choiceSuccess1 _ _ _ _ _ _ _ hnt =>
    apply PegEval.choiceSuccess1
    rw [pegfCml, peg_eval_seq_SOME] at hnt ⊢
    obtain ⟨i1, r1, r2, eo1, h1, h2, hr0⟩ := hnt
    cases h2 with
    | empty s c =>
      refine ⟨i ++ sfx, r1, [], eo1, ?_, PegEval.empty (i ++ sfx) [], ?_⟩
      · simpa [pnt] using nUQConstructorName_input_monotone i0 i r1 eo1 sfx h1
      · simpa using hr0
  | choiceSuccess2 _ _ _ _ _ _ _ fl fe hfail htail =>
    cases htail with
    | choiceSuccess1 _ _ _ _ _ _ _ htok =>
      rw [peg_eval_tok_SOME] at htok
      obtain ⟨tk, l, hP, hi0, rfl, rfl⟩ := htok
      obtain rfl := hi0
      apply PegEval.choiceSuccess2
      · exact ntPegfCmlNtTok_failure_append .nUQConstructorName _ _ _ hlookN
          tk l i fl fe sfx hfail
      · apply PegEval.choiceSuccess1
        exact PegEval.tokSuccess (tk, l) (i ++ sfx) _ _ hP
    | choiceSuccess2 _ _ _ _ _ _ _ _ _ _ hnot =>
      cases hnot with
      | notSuccess e s c fr hpe' his =>
        cases hpe'
        simp [isFailure] at his

/-- The `nV` rule's ordered choice (`pegV`). -/
private noncomputable def pegVRule : List PSym := [
  .tok (fun t => (destAlphaT t).bind (fun s =>
      if s ∉ ({ofString "before", ofString "div", ofString "mod", ofString "o"} : Set _) ∧
          s ≠ ofString "" ∧ !isUpperChar (strsub s 0) then some () else none) = some ())
    (fun t => bindNT .nV (mktokLf t)),
  pegfCml (tokSymP (fun s =>
    Flapjack.CakeParser.Grammar.validPrefixSym (MlString.explode s))) (bindNT .nV)]

/-- The `nOpID` rule's ordered choice. -/
private def nOpIDRule : List PSym := [
  .tok (fun t => (destLongidT t).bind (fun p =>
      if p.2 ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nOpID (mktokLf t)),
  .tok (fun t => (destSymbolT t).bind (fun s =>
      if s ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nOpID (mktokLf t)),
  .tok (fun t => (destAlphaT t).bind (fun s =>
      if s ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nOpID (mktokLf t)),
  pegfCml (tokeq .starT) (bindNT .nOpID),
  pegfCml (tokeq .equalsT) (bindNT .nOpID)]

/-- Original `nV_input_monotone` (`pegCompleteScript.sml:1048`): a successful
    `nV` parse survives appending to the rest of the input. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nV_input_monotone"]
theorem nV_input_monotone
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nV) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nV) id) (.success (i ++ sfx) r eo) := by
  rw [peg_eval_NT_SOME] at h ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nV) = some (choicelCml pegVRule) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, pegV, pegVRule]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hrule, ?_⟩
  exact choicelHeadTok_success_append pegVRule (by
      intro s hs
      simp only [pegVRule, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact HeadTok.tok _ _
      · exact HeadTok.pegf _ _ _) i0 i r0 eo sfx hpe

/-- Original `nOpID_input_monotone` (`pegCompleteScript.sml:1069`): a successful
    `nOpID` parse survives appending to the rest of the input. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nOpID_input_monotone"]
theorem nOpID_input_monotone
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nOpID) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nOpID) id) (.success (i ++ sfx) r eo) := by
  rw [peg_eval_NT_SOME] at h ⊢
  obtain ⟨r0, rule, hr, hlook, hpe⟩ := h
  have hrule : cmlPEG.rules.lookup (mkNT .nOpID) = some (choicelCml nOpIDRule) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, nOpIDRule]
    rfl
  rw [hrule] at hlook
  obtain rfl := Option.some.inj hlook
  refine ⟨r0, _, hr, hrule, ?_⟩
  exact choicelHeadTok_success_append nOpIDRule (by
      intro s hs
      simp only [nOpIDRule, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact HeadTok.tok _ _
      · exact HeadTok.tok _ _
      · exact HeadTok.tok _ _
      · exact HeadTok.pegf _ _ _
      · exact HeadTok.pegf _ _ _) i0 i r0 eo sfx hpe

end Flapjack.CakeParser
