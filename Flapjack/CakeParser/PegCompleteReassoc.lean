module

public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Counterpart for the reassociation lemmas of the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

HOL's `left_insert1`/`left_insert2`/`left_insert` are polymorphic in the
parse-tree carrier.  The CakeML compiler's own trees are
`Flapjack.CakeParser.ParseTree`, over which `PegComplete.lean` renders the
`ptree_loc_*` location laws; the grammar-theory statements of the completeness
proof use the generic `Flapjack.Misc.Grammar.ParseTree`, where `mkNd`,
`valid_lptree`, `real_fringe` and `ptree_head` live.  This module transcribes
the same insertion clauses for that carrier and ports the reassociation lemmas
over it.
-/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

attribute [local instance] Classical.propDecidable

/-- The generic grammar-tree carrier at the CakeML token/nonterminal/location
    instance, over which the grammar-theory completeness statements live. -/
abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs

/-- The generic grammar-tree carrier, spelled out where `ParseTree` alone would
    resolve to the CakeML tree in this namespace. -/
local notation "PTree" => Flapjack.Misc.Grammar.ParseTree

/-- The span of a node is its recorded span. -/
theorem treeLoc_node {α β : Type} (n : Sum β Nat) (loc : Locs)
    (children : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    treeLoc (.node (n, loc) children) = loc := rfl

/-- The span of a rebuilt node is its children's merged span. -/
theorem treeLoc_mkNd {α β : Type} (n : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    treeLoc (mkNd n subs) = treeListLoc subs := rfl

/-- A non-empty span list merges its head with the rest. -/
private theorem mergeListLocs_cons_ne (a : Locs) (rest : List Locs) (h : rest ≠ []) :
    mergeListLocs (a :: rest) = mergeLocs a (mergeListLocs rest) := by
  cases rest with
  | nil => exact absurd rfl h
  | cons b bs =>
    cases bs with
    | nil => simp [mergeListLocs, mergeLocs]
    | cons c cs =>
      simp only [mergeListLocs]
      rw [mergeListLocs_cons_ne a (c :: cs) (by simp)]
      rw [mergeListLocs_cons_ne b (c :: cs) (by simp)]
      rw [mergeLocs_snd]

/-- A child list of two or more elements merges its head's span with the rest. -/
theorem treeListLoc_cons_cons {α β : Type}
    (a b : Flapjack.Misc.Grammar.ParseTree α β Locs)
    (rest : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    treeListLoc (a :: b :: rest) = mergeLocs (treeLoc a) (treeListLoc (b :: rest)) := by
  cases rest with
  | nil => simp [treeListLoc, mergeListLocs, mergeLocs]
  | cons c cs =>
    simp only [treeListLoc, List.map_cons]
    rw [mergeListLocs_cons_ne (treeLoc a) _ (by simp)]

/-- HOL's `left_insert1` over the generic grammar tree: insert `pt` at the
    leftmost position of an `nEapp` spine, merging the source spans.  The four
    clauses are HOL's `left_insert1_def` verbatim. -/
def leftInsert1Gen (pt : PT) : PT → PT
  | .leaf (symbol, loc) => .leaf (symbol, mergeLocs (treeLoc pt) loc)
  | .node (n, loc) subs =>
    match subs with
    | [] => .node (n, mergeLocs (treeLoc pt) loc) [pt]
    | [x] => mkNd n [mkNd n [pt], x]
    | x :: xs => mkNd n (leftInsert1Gen pt x :: xs)

theorem leftInsert1Gen_node_nil (subpt : PT) (n : Sum Nonterminal Nat) (loc : Locs) :
    leftInsert1Gen subpt (.node (n, loc) []) =
      .node (n, mergeLocs (treeLoc subpt) loc) [subpt] := by
  simp [leftInsert1Gen]

theorem leftInsert1Gen_node_single (subpt x : PT) (n : Sum Nonterminal Nat) (loc : Locs) :
    leftInsert1Gen subpt (.node (n, loc) [x]) = mkNd n [mkNd n [subpt], x] := by
  simp [leftInsert1Gen]

theorem leftInsert1Gen_node_cons (subpt x y : PT) (ys : List PT)
    (n : Sum Nonterminal Nat) (loc : Locs) :
    leftInsert1Gen subpt (.node (n, loc) (x :: y :: ys)) =
      mkNd n (leftInsert1Gen subpt x :: y :: ys) := by
  simp [leftInsert1Gen]

/-- Original `ptree_loc_left_insert1` (`pegCompleteScript.sml:355`): inserting
    a tree at the leftmost position of an `nEapp` spine merges the inserted
    tree's span with the spine's span. -/
theorem treeLoc_leftInsert1Gen (subpt pt : PT) (hv : validLocs pt) :
    treeLoc (leftInsert1Gen subpt pt) = mergeLocs (treeLoc subpt) (treeLoc pt) := by
  refine Flapjack.Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => validLocs pt →
      treeLoc (leftInsert1Gen subpt pt) = mergeLocs (treeLoc subpt) (treeLoc pt))
    (motive_2 := fun pts => ∀ x ∈ pts, validLocs x →
      treeLoc (leftInsert1Gen subpt x) = mergeLocs (treeLoc subpt) (treeLoc x))
    ?_ ?_ ?_ ?_ pt hv
  · intro s _
    rfl
  · intro nl children ih hv
    obtain ⟨n, loc⟩ := nl
    simp only [validLocs] at hv
    obtain ⟨hloc, hchildren⟩ := hv
    cases children with
    | nil =>
      rw [leftInsert1Gen_node_nil, treeLoc_node, treeLoc_node]
    | cons x xs =>
      cases xs with
      | nil =>
        rw [leftInsert1Gen_node_single, treeLoc_mkNd, treeListLoc_cons_cons,
          treeLoc_mkNd, treeListLoc_singleton, treeLoc_node, hloc,
          treeListLoc_singleton]
      | cons y ys =>
        rw [leftInsert1Gen_node_cons, treeLoc_mkNd, treeListLoc_cons_cons,
          ih x (by simp) (hchildren x (by simp)), treeLoc_node, hloc,
          treeListLoc_cons_cons, mergeLocs_fst, mergeLocs_snd]
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

/-- The induction motive of `eapp_reassociated`: the reassociation statement
    for one parse tree. -/
private def eappReassocMotive (pt : PT) : Prop :=
  ∀ (bpt : PT) (pf bf : List (Token × Locs)),
    validLptree cmlG pt → treeHead pt = .nt (mkNT .nEapp) →
    realFringe pt = pf.map (Prod.map Symbol.tok id) →
    validLptree cmlG bpt → treeHead bpt = .nt (mkNT .nEbase) →
    realFringe bpt = bf.map (Prod.map Symbol.tok id) →
    ∃ pt' bpt', validLptree cmlG pt' ∧ validLptree cmlG bpt' ∧
      leftLoc (treeLoc bpt') = leftLoc (treeLoc pt) ∧
      rightLoc (treeLoc pt') = rightLoc (treeLoc bpt) ∧
      treeHead pt' = .nt (mkNT .nEapp) ∧ treeHead bpt' = .nt (mkNT .nEbase) ∧
      realFringe bpt' ++ realFringe pt' = (pf ++ bf).map (Prod.map Symbol.tok id) ∧
      mkNd (mkNT .nEapp) [pt, bpt] = leftInsert1Gen bpt' pt'

/-- Original `eapp_reassociated` (`pegCompleteScript.sml:416`): an applied
    expression's spine can be reassociated so that a base expression taken from
    its right becomes a valid base tree on the left and a valid applied
    expression on the right, with `left_insert1` rebuilding the original tree.
    HOL proves it by induction on the parse tree (`ptree_ind`) and splits the
    grammar production of each `nEapp` node; the Lean proof follows the same
    tree induction, splitting the fringe with `MAP_EQ_APPEND` and using the
    `leftInsert1Gen`/location laws.  HOL's `left_insert1` is rendered here at
    the generic grammar-tree carrier (see the module note). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "eapp_reassociated"]
theorem eapp_reassociated (pt bpt : PT) (pf bf : List (Token × Locs))
    (h : validLptree cmlG pt ∧ treeHead pt = .nt (mkNT .nEapp) ∧
      realFringe pt = pf.map (Prod.map Symbol.tok id) ∧
      validLptree cmlG bpt ∧ treeHead bpt = .nt (mkNT .nEbase) ∧
      realFringe bpt = bf.map (Prod.map Symbol.tok id)) :
    ∃ pt' bpt', validLptree cmlG pt' ∧ validLptree cmlG bpt' ∧
      leftLoc (treeLoc bpt') = leftLoc (treeLoc pt) ∧
      rightLoc (treeLoc pt') = rightLoc (treeLoc bpt) ∧
      treeHead pt' = .nt (mkNT .nEapp) ∧ treeHead bpt' = .nt (mkNT .nEbase) ∧
      realFringe bpt' ++ realFringe pt' =
        (pf ++ bf).map (Prod.map Symbol.tok id) ∧
      mkNd (mkNT .nEapp) [pt, bpt] = leftInsert1Gen bpt' pt' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  revert h1 h2 h3 h4 h5 h6 bpt pf bf
  show eappReassocMotive pt
  refine Flapjack.Misc.Grammar.ParseTree.rec (motive_1 := eappReassocMotive)
    (motive_2 := fun children => ∀ c ∈ children, eappReassocMotive c)
    ?_ ?_ ?_ ?_ pt
  · intro s bpt pf bf h1 h2 h3 h4 h5 h6
    obtain ⟨sym, l⟩ := s
    simp only [treeHead] at h2
    cases pf with
    | nil => simp [Flapjack.Misc.Grammar.realFringe] at h3
    | cons hd tl =>
      obtain ⟨t, l'⟩ := hd
      simp only [Flapjack.Misc.Grammar.realFringe, List.map_cons, Prod.map,
        List.cons.injEq, Prod.mk.injEq] at h3
      obtain ⟨⟨hsym, -⟩, -⟩ := h3
      rw [h2] at hsym
      exact absurd hsym (by simp)
  · intro nl children ih bpt pf bf h1 h2 h3 h4 h5 h6
    obtain ⟨n, l⟩ := nl
    simp only [treeHead] at h2
    injection h2 with h2
    subst h2
    rw [(valid_lptree_thm cmlG).2 (mkNT .nEapp) l children] at h1
    obtain ⟨hloc, ⟨prods, hlook, hprod⟩, hvalid⟩ := h1
    rw [cmlG_lookup_Eapp] at hlook
    obtain rfl := Option.some.inj hlook
    simp only [realFringe, treesRealFringe_eq_flatten] at h3
    rcases hprod with hprod | hprod
    · cases children with
      | nil => simp at hprod
      | cons c1 rest =>
        cases rest with
        | nil => simp at hprod
        | cons c2 rest2 =>
          cases rest2 with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod
            obtain ⟨hhead1, hhead2, -⟩ := hprod
            simp only [List.map_cons, List.map_nil, List.flatten_cons,
              List.flatten_nil, List.append_nil] at h3
            obtain ⟨pf1, pf2, hpf, hf1, hf2⟩ :=
              map_eq_append_split (Prod.map Symbol.tok id) pf (realFringe c1)
                (realFringe c2) h3.symm
            have hc1v : validLptree cmlG c1 := hvalid c1 (by simp)
            have hc2v : validLptree cmlG c2 := hvalid c2 (by simp)
            obtain ⟨mid, left, hv1, hv2, hl, hr, hh1, hh2, hfr, hins⟩ :=
              ih c1 (by simp) c2 pf1 pf2 hc1v hhead1 hf1.symm hc2v hhead2 hf2.symm
            have hlocs : l = mergeLocs (treeLoc c1) (treeLoc c2) := by
              rw [hloc, treeListLoc_cons_cons]
              simp [treeListLoc_singleton]
            refine ⟨mkNd (mkNT .nEapp) [mid, bpt], left, ?_, hv2, ?_, ?_, ?_, hh2, ?_, ?_⟩
            · rw [validLptree_mkNd]
              refine ⟨⟨_, cmlG_lookup_Eapp, ?_⟩, ?_⟩
              · simp [hh1, h5]
              · intro p hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl
                · exact hv1
                · exact h4
            · rw [hl, hlocs, treeLoc_node, leftLoc_mergeLocs]
            · rw [treeLoc_mkNd, treeListLoc_cons_cons, treeListLoc_singleton,
                rightLoc_mergeLocs]
            · rw [treeHead_mkNd]
            · rw [realFringe_mkNd]
              simp only [List.map_cons, List.map_nil, List.flatten_cons,
                List.flatten_nil, List.append_nil]
              rw [← List.append_assoc, hfr, h6, ← List.map_append, ← hpf]
            · simp only [mkNd]
              rw [leftInsert1Gen_node_cons]
              have hpt : Flapjack.Misc.Grammar.ParseTree.node (mkNT .nEapp, l) [c1, c2] =
                  mkNd (mkNT .nEapp) [c1, c2] := by
                rw [hlocs, mkNd, treeListLoc_cons_cons, treeListLoc_singleton]
              rw [hpt, hins, mkNd]
          | cons c3 rest3 => simp at hprod
    · cases children with
      | nil => simp at hprod
      | cons c1 rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod
          obtain ⟨hprod, -⟩ := hprod
          simp only [List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil] at h3
          have hc1v : validLptree cmlG c1 := hvalid c1 (by simp)
          have hlocs : l = treeLoc c1 := by
            rw [hloc]
            simp [treeListLoc_singleton]
          refine ⟨mkNd (mkNT .nEapp) [bpt], c1, ?_, hc1v, ?_, ?_, ?_, hprod, ?_, ?_⟩
          · rw [validLptree_mkNd]
            refine ⟨⟨_, cmlG_lookup_Eapp, ?_⟩, ?_⟩
            · simp [h5]
            · intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst hp
              exact h4
          · rw [hlocs, treeLoc_node]
          · rw [treeLoc_mkNd, treeListLoc_singleton]
          · rw [treeHead_mkNd]
          · rw [realFringe_mkNd]
            simp only [List.map_cons, List.map_nil, List.flatten_cons,
              List.flatten_nil, List.append_nil]
            rw [h3, h6, ← List.map_append]
          · simp only [mkNd]
            rw [leftInsert1Gen_node_single]
            have hpt : Flapjack.Misc.Grammar.ParseTree.node (mkNT .nEapp, l) [c1] =
                mkNd (mkNT .nEapp) [c1] := by
              rw [hlocs, mkNd, treeListLoc_singleton]
            rw [hpt]
            rfl
        | cons c2 rest2 => simp at hprod
  · intro c hc
    cases hc
  · intro head tail ihhead ihtail c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihhead
    · exact ihtail c hc

/-- HOL types are always inhabited; this instance lets the reviewed `holHd`
    stand for HOL's total `HD` on parse trees. -/
instance : Nonempty PT := ⟨.leaf (Symbol.tok .newlineT, .locs .unknownPt .unknownPt)⟩

/-- HOL's `leftmost` over the generic grammar tree: the leftmost `nTbase`
    child, or the tree itself when there is none. -/
noncomputable def leftmostGen : PT → PT
  | .leaf s => .leaf s
  | .node (n, l) args =>
    if args ≠ [] ∧ n = mkNT .nTbase then holHd args
    else
      match args with
      | [] => .node (n, l) args
      | h :: _ => leftmostGen h

theorem leftmostGen_mkNd_DType (x y : PT) :
    leftmostGen (mkNd (mkNT .nDType) [x, y]) = leftmostGen x := by
  simp [leftmostGen, mkNd]

theorem leftmostGen_mkNd_DType_single (x : PT) :
    leftmostGen (mkNd (mkNT .nDType) [x]) = leftmostGen x := by
  simp [leftmostGen, mkNd]

theorem leftmostGen_mkNd_Tbase (y : PT) :
    leftmostGen (mkNd (mkNT .nTbase) [y]) = y := by
  simp [leftmostGen, mkNd, holHd]

/-- HOL's `left_insert2` over the generic grammar tree: insert `pt` at the
    leftmost position of a `nDType` spine.  The four clauses are HOL's
    `left_insert2_def` verbatim. -/
noncomputable def leftInsert2Gen (pt : PT) : PT → PT
  | .leaf (symbol, loc) => .leaf (symbol, mergeLocs (treeLoc pt) loc)
  | .node (n, loc) subs =>
    match subs with
    | [] => .node (n, mergeLocs (treeLoc pt) loc) [pt]
    | [.node (_, _) [tyop]] => mkNd n [mkNd n [pt], tyop]
    | x :: ys => mkNd n (leftInsert2Gen pt x :: ys)

theorem leftInsert2Gen_node_nil (subpt : PT) (n : Sum Nonterminal Nat) (loc : Locs) :
    leftInsert2Gen subpt (.node (n, loc) []) =
      .node (n, mergeLocs (treeLoc subpt) loc) [subpt] := by
  simp [leftInsert2Gen]

theorem leftInsert2Gen_node_tyop (subpt tyop : PT) (n k : Sum Nonterminal Nat)
    (loc l : Locs) :
    leftInsert2Gen subpt (.node (n, loc) [.node (k, l) [tyop]]) =
      mkNd n [mkNd n [subpt], tyop] := by
  simp [leftInsert2Gen]

theorem leftInsert2Gen_node_single_leaf (subpt : PT) (n : Sum Nonterminal Nat)
    (loc : Locs) (s : Symbol Token Nonterminal) (l : Locs) :
    leftInsert2Gen subpt (.node (n, loc) [.leaf (s, l)]) =
      mkNd n [leftInsert2Gen subpt (.leaf (s, l))] := by
  simp [leftInsert2Gen]

theorem leftInsert2Gen_node_single_node_nil (subpt : PT) (n k : Sum Nonterminal Nat)
    (loc l : Locs) :
    leftInsert2Gen subpt (.node (n, loc) [.node (k, l) []]) =
      mkNd n [leftInsert2Gen subpt (.node (k, l) [])] := by
  simp [leftInsert2Gen]

theorem leftInsert2Gen_node_single_node_cons (subpt : PT) (n k : Sum Nonterminal Nat)
    (loc l : Locs) (a b : PT) (rest : List PT) :
    leftInsert2Gen subpt (.node (n, loc) [.node (k, l) (a :: b :: rest)]) =
      mkNd n [leftInsert2Gen subpt (.node (k, l) (a :: b :: rest))] := by
  simp [leftInsert2Gen]

theorem leftInsert2Gen_node_cons_cons (subpt x y : PT) (ys : List PT)
    (n : Sum Nonterminal Nat) (loc : Locs) :
    leftInsert2Gen subpt (.node (n, loc) (x :: y :: ys)) =
      mkNd n (leftInsert2Gen subpt x :: y :: ys) := by
  simp [leftInsert2Gen]

/-- The grammar's `nDType` production: a type is a type followed by a type
    operator, or a base type. -/
theorem cmlG_lookup_DType :
    cmlG.rules.lookup (mkNT .nDType) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDType), .nt (mkNT .nTyOp)] ∨
          rhs = [.nt (mkNT .nTbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `ptree_loc_left_insert2` (`pegCompleteScript.sml:472`): inserting
    a tree at the leftmost position of a `nDType` spine merges the inserted
    tree's span with the spine's span. -/
theorem treeLoc_leftInsert2Gen (bpt dpt : PT) (hv : validLocs dpt) :
    treeLoc (leftInsert2Gen bpt dpt) = mergeLocs (treeLoc bpt) (treeLoc dpt) := by
  refine Flapjack.Misc.Grammar.ParseTree.rec
    (motive_1 := fun dpt => validLocs dpt →
      treeLoc (leftInsert2Gen bpt dpt) = mergeLocs (treeLoc bpt) (treeLoc dpt))
    (motive_2 := fun pts => ∀ x ∈ pts, validLocs x →
      treeLoc (leftInsert2Gen bpt x) = mergeLocs (treeLoc bpt) (treeLoc x))
    ?_ ?_ ?_ ?_ dpt hv
  · intro s _
    rfl
  · intro nl subs ih hv
    obtain ⟨n, loc⟩ := nl
    simp only [validLocs] at hv
    obtain ⟨hloc, hchildren⟩ := hv
    cases subs with
    | nil =>
      rw [leftInsert2Gen_node_nil, treeLoc_node, treeLoc_node]
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | leaf s =>
          obtain ⟨sym, l⟩ := s
          rw [leftInsert2Gen_node_single_leaf]
          rw [treeLoc_mkNd, treeListLoc_singleton,
            ih (.leaf (sym, l)) (by simp) (hchildren (.leaf (sym, l)) (by simp)),
            treeLoc_node, hloc, treeListLoc_singleton]
        | node nl2 subs2 =>
          obtain ⟨k, l⟩ := nl2
          cases subs2 with
          | nil =>
            rw [leftInsert2Gen_node_single_node_nil]
            rw [treeLoc_mkNd, treeListLoc_singleton,
              ih (.node (k, l) []) (by simp) (hchildren (.node (k, l) []) (by simp)),
              treeLoc_node, hloc, treeListLoc_singleton]
            simp [treeLoc_node]
          | cons tyop rest =>
            cases rest with
            | nil =>
              rw [leftInsert2Gen_node_tyop]
              rw [treeLoc_mkNd, treeListLoc_cons_cons, treeLoc_mkNd,
                treeListLoc_singleton, treeLoc_node, hloc]
              have hinner := hchildren (.node (k, l) [tyop]) (by simp)
              simp only [validLocs] at hinner
              obtain ⟨hl, -⟩ := hinner
              simp [treeLoc_node, treeListLoc_singleton, hl]
            | cons t2 rest2 =>
              rw [leftInsert2Gen_node_single_node_cons]
              rw [treeLoc_mkNd, treeListLoc_singleton,
                ih (.node (k, l) (tyop :: t2 :: rest2)) (by simp)
                  (hchildren (.node (k, l) (tyop :: t2 :: rest2)) (by simp)),
                treeLoc_node, hloc, treeListLoc_singleton]
              simp [treeLoc_node]
      | cons y ys =>
        rw [leftInsert2Gen_node_cons_cons, treeLoc_mkNd, treeListLoc_cons_cons,
          ih x (by simp) (hchildren x (by simp)), treeLoc_node, hloc,
          treeListLoc_cons_cons, mergeLocs_fst, mergeLocs_snd]
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

/-- The grammar's `nTbase` production: a type variable, a type operator, or a
    parenthesised type list or type. -/
theorem cmlG_lookup_Tbase :
    cmlG.rules.lookup (mkNT .nTbase) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ m, rhs = [.tok (.tyvarT m)]) ∨
          rhs = [.nt (mkNT .nTyOp)] ∨
          rhs = [.tok .lparT, .nt (mkNT .nTypeList2), .tok .rparT, .nt (mkNT .nTyOp)] ∨
          rhs = [.tok .lparT, .nt (mkNT .nType), .tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- The induction motive of `dtype_reassociated`: the reassociation statement
    for one parse tree. -/
private def dtypeReassocMotive (pt : PT) : Prop :=
  ∀ (bpt : PT) (pf bf : List (Token × Locs)),
    validLptree cmlG pt → treeHead pt = .nt (mkNT .nDType) →
    realFringe pt = pf.map (Prod.map Symbol.tok id) →
    validLptree cmlG bpt → treeHead bpt = .nt (mkNT .nTyOp) →
    realFringe bpt = bf.map (Prod.map Symbol.tok id) →
    ∃ pt' bpt', validLptree cmlG pt' ∧ validLptree cmlG bpt' ∧
      validLptree cmlG (leftmostGen pt') ∧
      treeHead (leftmostGen pt') = .nt (mkNT .nTyOp) ∧
      treeHead pt' = .nt (mkNT .nDType) ∧ treeHead bpt' = .nt (mkNT .nTbase) ∧
      realFringe bpt' ++ realFringe pt' = (pf ++ bf).map (Prod.map Symbol.tok id) ∧
      leftLoc (treeLoc bpt') = leftLoc (treeLoc pt) ∧
      rightLoc (treeLoc pt') = rightLoc (treeLoc bpt) ∧
      mkNd (mkNT .nDType) [pt, bpt] = leftInsert2Gen bpt' pt'

/-- Original `dtype_reassociated` (`pegCompleteScript.sml:525`): a type spine
    followed by a type operator can be reassociated into a base type on the
    left and a type on the right, with `left_insert2` rebuilding the original
    tree and `leftmost` giving the trailing type operator.  HOL proves it by
    `ptree_ind` and splits the `nDType` production; the Lean proof is the same
    induction with the `MAP_EQ_APPEND` fringe split.  HOL's `left_insert2` and
    `leftmost` are rendered at the generic grammar-tree carrier (see the module
    note). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "dtype_reassociated"]
theorem dtype_reassociated (pt bpt : PT) (pf bf : List (Token × Locs))
    (h : validLptree cmlG pt ∧ treeHead pt = .nt (mkNT .nDType) ∧
      realFringe pt = pf.map (Prod.map Symbol.tok id) ∧
      validLptree cmlG bpt ∧ treeHead bpt = .nt (mkNT .nTyOp) ∧
      realFringe bpt = bf.map (Prod.map Symbol.tok id)) :
    ∃ pt' bpt', validLptree cmlG pt' ∧ validLptree cmlG bpt' ∧
      validLptree cmlG (leftmostGen pt') ∧
      treeHead (leftmostGen pt') = .nt (mkNT .nTyOp) ∧
      treeHead pt' = .nt (mkNT .nDType) ∧ treeHead bpt' = .nt (mkNT .nTbase) ∧
      realFringe bpt' ++ realFringe pt' = (pf ++ bf).map (Prod.map Symbol.tok id) ∧
      leftLoc (treeLoc bpt') = leftLoc (treeLoc pt) ∧
      rightLoc (treeLoc pt') = rightLoc (treeLoc bpt) ∧
      mkNd (mkNT .nDType) [pt, bpt] = leftInsert2Gen bpt' pt' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  revert h1 h2 h3 h4 h5 h6 bpt pf bf
  show dtypeReassocMotive pt
  refine Flapjack.Misc.Grammar.ParseTree.rec (motive_1 := dtypeReassocMotive)
    (motive_2 := fun children => ∀ c ∈ children, dtypeReassocMotive c)
    ?_ ?_ ?_ ?_ pt
  · intro s bpt pf bf h1 h2 h3 h4 h5 h6
    obtain ⟨sym, l⟩ := s
    simp only [treeHead] at h2
    cases pf with
    | nil => simp [Flapjack.Misc.Grammar.realFringe] at h3
    | cons hd tl =>
      obtain ⟨t, l'⟩ := hd
      simp only [Flapjack.Misc.Grammar.realFringe, List.map_cons, Prod.map,
        List.cons.injEq, Prod.mk.injEq] at h3
      obtain ⟨⟨hsym, -⟩, -⟩ := h3
      rw [h2] at hsym
      exact absurd hsym (by simp)
  · intro nl children ih bpt pf bf h1 h2 h3 h4 h5 h6
    obtain ⟨n, l⟩ := nl
    simp only [treeHead] at h2
    injection h2 with h2
    subst h2
    rw [(valid_lptree_thm cmlG).2 (mkNT .nDType) l children] at h1
    obtain ⟨hloc, ⟨prods, hlook, hprod⟩, hvalid⟩ := h1
    rw [cmlG_lookup_DType] at hlook
    obtain rfl := Option.some.inj hlook
    simp only [realFringe, treesRealFringe_eq_flatten] at h3
    rcases hprod with hprod | hprod
    · cases children with
      | nil => simp at hprod
      | cons c1 rest =>
        cases rest with
        | nil => simp at hprod
        | cons c2 rest2 =>
          cases rest2 with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod
            obtain ⟨hhead1, hhead2, -⟩ := hprod
            simp only [List.map_cons, List.map_nil, List.flatten_cons,
              List.flatten_nil, List.append_nil] at h3
            obtain ⟨pf1, pf2, hpf, hf1, hf2⟩ :=
              map_eq_append_split (Prod.map Symbol.tok id) pf (realFringe c1)
                (realFringe c2) h3.symm
            have hc1v : validLptree cmlG c1 := hvalid c1 (by simp)
            have hc2v : validLptree cmlG c2 := hvalid c2 (by simp)
            obtain ⟨mid, left, hv1, hv2, hlmv, hlmh, hh1, hh2, hfr, hl, hr, hins⟩ :=
              ih c1 (by simp) c2 pf1 pf2 hc1v hhead1 hf1.symm hc2v hhead2 hf2.symm
            have hlocs : l = mergeLocs (treeLoc c1) (treeLoc c2) := by
              rw [hloc, treeListLoc_cons_cons]
              simp [treeListLoc_singleton]
            refine ⟨mkNd (mkNT .nDType) [mid, bpt], left, ?_, hv2, ?_, ?_, ?_, hh2,
              ?_, ?_, ?_, ?_⟩
            · rw [validLptree_mkNd]
              refine ⟨⟨_, cmlG_lookup_DType, ?_⟩, ?_⟩
              · simp [hh1, h5]
              · intro p hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl
                · exact hv1
                · exact h4
            · rw [leftmostGen_mkNd_DType]
              exact hlmv
            · rw [leftmostGen_mkNd_DType]
              exact hlmh
            · rw [treeHead_mkNd]
            · rw [realFringe_mkNd]
              simp only [List.map_cons, List.map_nil, List.flatten_cons,
                List.flatten_nil, List.append_nil]
              rw [← List.append_assoc, hfr, h6, ← List.map_append, ← hpf]
            · rw [hl, hlocs, treeLoc_node, leftLoc_mergeLocs]
            · rw [treeLoc_mkNd, treeListLoc_cons_cons, treeListLoc_singleton,
                rightLoc_mergeLocs]
            · simp only [mkNd]
              rw [leftInsert2Gen_node_cons_cons]
              have hpt : Flapjack.Misc.Grammar.ParseTree.node (mkNT .nDType, l) [c1, c2] =
                  mkNd (mkNT .nDType) [c1, c2] := by
                rw [hlocs, mkNd, treeListLoc_cons_cons, treeListLoc_singleton]
              rw [hpt, hins]
              rfl
          | cons c3 rest3 => simp at hprod
    · cases children with
      | nil => simp at hprod
      | cons c1 rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod
          obtain ⟨hprod, -⟩ := hprod
          simp only [List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil] at h3
          have hc1v : validLptree cmlG c1 := hvalid c1 (by simp)
          have hlocs : l = treeLoc c1 := by
            rw [hloc]
            simp [treeListLoc_singleton]
          refine ⟨mkNd (mkNT .nDType) [mkNd (mkNT .nTbase) [bpt]], c1, ?_, hc1v,
            ?_, ?_, ?_, hprod, ?_, ?_, ?_, ?_⟩
          · rw [validLptree_mkNd]
            refine ⟨⟨_, cmlG_lookup_DType, ?_⟩, ?_⟩
            · simp [treeHead_mkNd]
            · intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst hp
              rw [validLptree_mkNd]
              refine ⟨⟨_, cmlG_lookup_Tbase, ?_⟩, ?_⟩
              · simp [h5]
              · intro q hq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                subst hq
                exact h4
          · rw [leftmostGen_mkNd_DType_single, leftmostGen_mkNd_Tbase]
            exact h4
          · rw [leftmostGen_mkNd_DType_single, leftmostGen_mkNd_Tbase]
            exact h5
          · rw [treeHead_mkNd]
          · rw [realFringe_mkNd]
            simp only [List.map_cons, List.map_nil, List.flatten_cons,
              List.flatten_nil, List.append_nil]
            rw [realFringe_mkNd]
            simp only [List.map_cons, List.map_nil, List.flatten_cons,
              List.flatten_nil, List.append_nil]
            rw [h3, h6, ← List.map_append]
          · rw [hlocs, treeLoc_node]
          · rw [treeLoc_mkNd, treeListLoc_singleton, treeLoc_mkNd,
              treeListLoc_singleton]
          · simp only [mkNd]
            rw [leftInsert2Gen_node_tyop]
            have hpt : Flapjack.Misc.Grammar.ParseTree.node (mkNT .nDType, l) [c1] =
                mkNd (mkNT .nDType) [c1] := by
              rw [hlocs, mkNd, treeListLoc_singleton]
            rw [hpt]
            rfl
        | cons c2 rest2 => simp at hprod
  · intro c hc
    cases hc
  · intro head tail ihhead ihtail c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihhead
    · exact ihtail c hc

/-- HOL's `left_insert` over the generic grammar tree: insert `c` at the
    leftmost position of a left-associative spine headed by `p`, with `sep` as
    the separator.  The clauses are HOL's `left_insert_def` verbatim, with the
    non-matching node shape returned unchanged apart from its span. -/
noncomputable def leftInsertGen {α β : Type} (c : PTree α β Locs) (p : Sum β Nat)
    (sep : PTree α β Locs) : PTree α β Locs → PTree α β Locs
  | .leaf (symbol, loc) => .leaf (symbol, mergeLocs (treeLoc c) loc)
  | .node (n, loc) subs =>
    if n ≠ p then .node (n, mergeLocs (treeLoc c) loc) subs
    else
      match subs with
      | [c0] => mkNd p [mkNd p [c], sep, c0]
      | [p', s', c'] => mkNd p [leftInsertGen c p sep p', s', c']
      | _ => .node (n, mergeLocs (treeLoc c) loc) subs

theorem leftInsertGen_node_single {α β : Type} (c : PTree α β Locs) (p : Sum β Nat)
    (sep c0 : PTree α β Locs) (loc : Locs) :
    leftInsertGen c p sep (.node (p, loc) [c0]) = mkNd p [mkNd p [c], sep, c0] := by
  simp [leftInsertGen]

theorem leftInsertGen_node_three {α β : Type} (c : PTree α β Locs) (p : Sum β Nat)
    (sep p' s' c' : PTree α β Locs) (loc : Locs) :
    leftInsertGen c p sep (.node (p, loc) [p', s', c']) =
      mkNd p [leftInsertGen c p sep p', s', c'] := by
  simp [leftInsertGen]

/-- Original `ptree_loc_left_insert` (`pegCompleteScript.sml:601`): inserting a
    tree at the leftmost position of a left-associative spine merges the
    inserted tree's span with the spine's span. -/
theorem treeLoc_leftInsertGen {α β : Type} (c : PTree α β Locs) (p : Sum β Nat)
    (sep bpt : PTree α β Locs) (hv : validLocs bpt) :
    treeLoc (leftInsertGen c p sep bpt) = mergeLocs (treeLoc c) (treeLoc bpt) := by
  refine Flapjack.Misc.Grammar.ParseTree.rec
    (motive_1 := fun bpt => validLocs bpt →
      treeLoc (leftInsertGen c p sep bpt) = mergeLocs (treeLoc c) (treeLoc bpt))
    (motive_2 := fun pts => ∀ x ∈ pts, validLocs x →
      treeLoc (leftInsertGen c p sep x) = mergeLocs (treeLoc c) (treeLoc x))
    ?_ ?_ ?_ ?_ bpt hv
  · intro s _
    rfl
  · intro nl subs ih hv
    obtain ⟨n, loc⟩ := nl
    simp only [validLocs] at hv
    obtain ⟨hloc, hchildren⟩ := hv
    cases subs with
    | nil =>
      by_cases hnp : n = p
      · subst hnp
        simp [leftInsertGen, treeLoc, hloc, treeListLoc, mergeListLocs]
      · simp [leftInsertGen, hnp, treeLoc, hloc]
    | cons x xs =>
      cases xs with
      | nil =>
        by_cases hnp : n = p
        · subst hnp
          rw [leftInsertGen_node_single]
          simp [treeLoc_mkNd, treeLoc_node, hloc, treeListLoc, mergeListLocs]
        · simp [leftInsertGen, hnp, treeLoc, hloc]
      | cons y rest =>
        cases rest with
        | nil =>
          by_cases hnp : n = p
          · subst hnp
            simp [leftInsertGen, treeLoc, hloc, treeListLoc, mergeListLocs]
          · simp [leftInsertGen, hnp, treeLoc, hloc]
        | cons z rest2 =>
          cases rest2 with
          | nil =>
            by_cases hnp : n = p
            · subst hnp
              rw [leftInsertGen_node_three]
              simp [treeLoc_mkNd, treeLoc_node, hloc, treeListLoc, mergeListLocs,
                mergeLocs_fst, mergeLocs_snd,
                ih x (by simp) (hchildren x (by simp))]
            · simp [leftInsertGen, hnp, treeLoc, hloc]
          | cons w ws =>
            by_cases hnp : n = p
            · subst hnp
              simp [leftInsertGen, treeLoc, hloc, treeListLoc, mergeListLocs]
            · simp [leftInsertGen, hnp, treeLoc, hloc]
  · intro x hx
    cases hx
  · intro head tail ihhead ihtail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ihhead
    · exact ihtail x hx

/-- The induction motive of `lassoc_reassociated`: the reassociation statement
    for one parse tree, with the separator and right operand fixed. -/
private def lassocReassocMotive {α β : Type} (G : Grammar α β) (P : Sum β Nat)
    (SEP C : Symbol α β) (ppt : Flapjack.Misc.Grammar.ParseTree α β Locs) : Prop :=
  ∀ (spt cpt : Flapjack.Misc.Grammar.ParseTree α β Locs) (pf sf cf : List (α × Locs)),
    validLptree G ppt → treeHead ppt = .nt P →
    realFringe ppt = pf.map (Prod.map Symbol.tok id) →
    validLptree G spt → treeHead spt = SEP →
    realFringe spt = sf.map (Prod.map Symbol.tok id) →
    validLptree G cpt → treeHead cpt = C →
    realFringe cpt = cf.map (Prod.map Symbol.tok id) →
    ∃ cpt' spt' ppt', validLptree G ppt' ∧ treeHead ppt' = .nt P ∧
      validLptree G spt' ∧ treeHead spt' = SEP ∧
      validLptree G cpt' ∧ treeHead cpt' = C ∧
      realFringe cpt' ++ realFringe spt' ++ realFringe ppt' =
        (pf ++ sf ++ cf).map (Prod.map Symbol.tok id) ∧
      leftLoc (treeLoc cpt') = leftLoc (treeLoc ppt) ∧
      rightLoc (treeLoc ppt') = rightLoc (treeLoc cpt) ∧
      mkNd P [ppt, spt, cpt] = leftInsertGen cpt' P spt' ppt'

/-- Original `lassoc_reassociated` (`pegCompleteScript.sml:613`): for a
    left-associative production `P ::= P SEP C | C`, a `P` tree followed by a
    separator and a `C` tree reassociates into a `C` on the left, the separator,
    and a `P` on the right, with `left_insert` rebuilding the original tree.
    HOL proves it by `ptree_ind` and splits the production; the Lean proof is
    the same induction with the `MAP_EQ_APPEND` fringe split.  HOL's
    `left_insert` is rendered at the generic grammar-tree carrier
    (`leftInsertGen`, see the module note). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "lassoc_reassociated"]
theorem lassoc_reassociated {α β : Type} (G : Grammar α β) (P : Sum β Nat)
    (SEP C : Symbol α β) (ppt spt cpt : Flapjack.Misc.Grammar.ParseTree α β Locs)
    (pf sf cf : List (α × Locs))
    (h1 : holFapply G.rules P = (fun rhs : List (Symbol α β) =>
        rhs = [.nt P, SEP, C] ∨ rhs = [C]))
    (hrest : validLptree G ppt ∧ treeHead ppt = .nt P ∧
      realFringe ppt = pf.map (Prod.map Symbol.tok id) ∧
      validLptree G spt ∧ treeHead spt = SEP ∧
      realFringe spt = sf.map (Prod.map Symbol.tok id) ∧
      validLptree G cpt ∧ treeHead cpt = C ∧
      realFringe cpt = cf.map (Prod.map Symbol.tok id)) :
    ∃ cpt' spt' ppt', validLptree G ppt' ∧ treeHead ppt' = .nt P ∧
      validLptree G spt' ∧ treeHead spt' = SEP ∧
      validLptree G cpt' ∧ treeHead cpt' = C ∧
      realFringe cpt' ++ realFringe spt' ++ realFringe ppt' =
        (pf ++ sf ++ cf).map (Prod.map Symbol.tok id) ∧
      leftLoc (treeLoc cpt') = leftLoc (treeLoc ppt) ∧
      rightLoc (treeLoc ppt') = rightLoc (treeLoc cpt) ∧
      mkNd P [ppt, spt, cpt] = leftInsertGen cpt' P spt' ppt' := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrest
  revert h10 h9 h8 h7 h6 h5 h4 h3 h2 cf sf pf cpt spt
  show lassocReassocMotive G P SEP C ppt
  refine Flapjack.Misc.Grammar.ParseTree.rec
    (motive_1 := lassocReassocMotive G P SEP C)
    (motive_2 := fun children => ∀ c ∈ children, lassocReassocMotive G P SEP C c)
    ?_ ?_ ?_ ?_ ppt
  · intro s spt cpt pf sf cf h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨sym, l⟩ := s
    simp only [treeHead] at h3
    cases pf with
    | nil => simp [Flapjack.Misc.Grammar.realFringe] at h4
    | cons hd tl =>
      obtain ⟨t, l'⟩ := hd
      simp only [Flapjack.Misc.Grammar.realFringe, List.map_cons, Prod.map,
        List.cons.injEq, Prod.mk.injEq] at h4
      obtain ⟨⟨hsym, -⟩, -⟩ := h4
      rw [h3] at hsym
      exact absurd hsym (by simp)
  · intro nl children ih spt cpt pf sf cf h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨n, l⟩ := nl
    simp only [treeHead] at h3
    injection h3 with h3
    cases h3
    rw [(valid_lptree_thm G).2 P l children] at h2
    obtain ⟨hloc, ⟨prods, hlook, hprod⟩, hvalid⟩ := h2
    have hpred : prods = (fun rhs : List (Symbol α β) =>
        rhs = [.nt P, SEP, C] ∨ rhs = [C]) := by
      rw [← holFapply_of_lookup hlook]
      exact h1
    have hlook' : G.rules.lookup P = some (fun rhs : List (Symbol α β) =>
        rhs = [.nt P, SEP, C] ∨ rhs = [C]) := by
      rw [← hpred]
      exact hlook
    rw [hpred] at hprod
    change children.map treeHead = [.nt P, SEP, C] ∨
      children.map treeHead = [C] at hprod
    simp only [realFringe, treesRealFringe_eq_flatten] at h4
    rcases hprod with hprod | hprod
    · cases children with
      | nil => simp at hprod
      | cons c1 rest =>
        cases rest with
        | nil => simp at hprod
        | cons c2 rest2 =>
          cases rest2 with
          | nil => simp at hprod
          | cons c3 rest3 =>
            cases rest3 with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod
              obtain ⟨hh1, hh2, hh3, -⟩ := hprod
              simp only [List.map_cons, List.map_nil, List.flatten_cons,
                List.flatten_nil, List.append_nil] at h4
              obtain ⟨pf1, pf23, hpf, hf1, hf23⟩ :=
                map_eq_append_split (Prod.map Symbol.tok id) pf (realFringe c1)
                  (realFringe c2 ++ realFringe c3) h4.symm
              obtain ⟨pf2, pf3, hpf23, hf2, hf3⟩ :=
                map_eq_append_split (Prod.map Symbol.tok id) pf23 (realFringe c2)
                  (realFringe c3) hf23
              have hc1v : validLptree G c1 := hvalid c1 (by simp)
              have hc2v : validLptree G c2 := hvalid c2 (by simp)
              have hc3v : validLptree G c3 := hvalid c3 (by simp)
              obtain ⟨cpt', spt', ppt1, hv1, hh1', hv2, hh2', hv3, hh3', hfr,
                hl, hr, hins⟩ :=
                ih c1 (by simp) c2 c3 pf1 pf2 pf3 hc1v hh1 hf1.symm hc2v hh2
                  hf2.symm hc3v hh3 hf3.symm
              have hlocs : l = mergeLocs (treeLoc c1) (mergeLocs (treeLoc c2) (treeLoc c3)) := by
                rw [hloc, treeListLoc_cons_cons, treeListLoc_cons_cons,
                  treeListLoc_singleton]
              have hvP : validLptree G (mkNd P [ppt1, spt, cpt]) := by
                rw [validLptree_mkNd]
                refine ⟨⟨_, hlook', ?_⟩, ?_⟩
                · simp [hh1', h6, h9]
                · intro q hq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl | rfl
                  · exact hv1
                  · exact h5
                  · exact h8
              have hhP : treeHead (mkNd P [ppt1, spt, cpt]) = .nt P := treeHead_mkNd P _
              refine ⟨cpt', spt', mkNd P [ppt1, spt, cpt], hvP, hhP, hv2, hh2',
                hv3, hh3', ?_, ?_, ?_, ?_⟩
              · simp only [realFringe_mkNd, List.map_cons, List.map_nil,
                  List.flatten_cons, List.flatten_nil, List.append_nil]
                rw [← List.append_assoc, ← List.append_assoc, hfr, h7, h10,
                  ← List.map_append, ← List.map_append, hpf, hpf23]
                simp only [List.append_assoc]
              · rw [hl, hlocs, treeLoc_node, leftLoc_mergeLocs]
              · simp [treeLoc_mkNd, treeListLoc_cons_cons, treeListLoc_singleton,
                  rightLoc_mergeLocs]
              · change mkNd P [Flapjack.Misc.Grammar.ParseTree.node (P, l) [c1, c2, c3],
                    spt, cpt] =
                  leftInsertGen cpt' P spt'
                    (.node (P, treeListLoc [ppt1, spt, cpt]) [ppt1, spt, cpt])
                rw [leftInsertGen_node_three, ← hins]
                have hpt : Flapjack.Misc.Grammar.ParseTree.node (P, l) [c1, c2, c3] =
                    mkNd P [c1, c2, c3] := by
                  rw [hlocs, mkNd, treeListLoc_cons_cons, treeListLoc_cons_cons,
                    treeListLoc_singleton]
                rw [hpt]
            | cons c4 rest4 => simp at hprod
    · cases children with
      | nil => simp at hprod
      | cons c1 rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod
          obtain ⟨hc1, -⟩ := hprod
          simp only [List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil] at h4
          have hc1v : validLptree G c1 := hvalid c1 (by simp)
          have hlocs : l = treeLoc c1 := by
            rw [hloc]
            simp [treeListLoc_singleton]
          refine ⟨c1, spt, mkNd P [cpt], ?_, treeHead_mkNd P [cpt], h5, h6,
            hc1v, hc1, ?_, ?_, ?_, ?_⟩
          · rw [validLptree_mkNd]
            refine ⟨⟨_, hlook', ?_⟩, ?_⟩
            · simp [h9]
            · intro q hq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              subst hq
              exact h8
          · rw [realFringe_mkNd]
            simp only [List.map_cons, List.map_nil, List.flatten_cons,
              List.flatten_nil, List.append_nil, List.append_assoc]
            rw [h4, h7, h10, ← List.map_append, ← List.map_append]
          · rw [hlocs, treeLoc_node]
          · rw [treeLoc_mkNd, treeListLoc_singleton]
          · simp only [mkNd]
            rw [leftInsertGen_node_single]
            have hpt : Flapjack.Misc.Grammar.ParseTree.node (P, l) [c1] =
                Flapjack.Misc.Grammar.ParseTree.node (P, treeListLoc [c1]) [c1] := by
              rw [hlocs, treeListLoc_singleton]
            simp only [mkNd]
            rw [hpt]
        | cons c2 rest2 => simp at hprod
  · intro c hc
    cases hc
  · intro head tail ihhead ihtail c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihhead
    · exact ihtail c hc

end Flapjack.CakeParser



