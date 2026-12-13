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

/-- The generic grammar-tree carrier at the CakeML token/nonterminal/location
    instance, over which the grammar-theory completeness statements live. -/
abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs

/-- The span of a node is its recorded span. -/
theorem treeLoc_node (n : Sum Nonterminal Nat) (loc : Locs) (children : List PT) :
    treeLoc (.node (n, loc) children) = loc := rfl

/-- The span of a rebuilt node is its children's merged span. -/
theorem treeLoc_mkNd (n : Sum Nonterminal Nat) (subs : List PT) :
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
theorem treeListLoc_cons_cons (a b : PT) (rest : List PT) :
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
    (h1 : validLptree cmlG pt) (h2 : treeHead pt = .nt (mkNT .nEapp))
    (h3 : realFringe pt = pf.map (Prod.map Symbol.tok id))
    (h4 : validLptree cmlG bpt) (h5 : treeHead bpt = .nt (mkNT .nEbase))
    (h6 : realFringe bpt = bf.map (Prod.map Symbol.tok id)) :
    ∃ pt' bpt', validLptree cmlG pt' ∧ validLptree cmlG bpt' ∧
      leftLoc (treeLoc bpt') = leftLoc (treeLoc pt) ∧
      rightLoc (treeLoc pt') = rightLoc (treeLoc bpt) ∧
      treeHead pt' = .nt (mkNT .nEapp) ∧ treeHead bpt' = .nt (mkNT .nEbase) ∧
      realFringe bpt' ++ realFringe pt' =
        (pf ++ bf).map (Prod.map Symbol.tok id) ∧
      mkNd (mkNT .nEapp) [pt, bpt] = leftInsert1Gen bpt' pt' := by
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

end Flapjack.CakeParser
