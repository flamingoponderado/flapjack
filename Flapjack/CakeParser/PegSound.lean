module

public import Flapjack.CakeParser.PegCml
public import Flapjack.Misc.GrammarTheory

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegSoundScript.sml`: the `mkNd` tree laws the
PEG soundness proof builds on.  The trees are the reviewed grammar carrier
`Flapjack.Misc.Grammar.ParseTree` at `Locs` locations, `mkNd` is the reviewed
`cakeml/compiler/parsing/cmlPEGScript.sml` definition, and HOL's
`MAP ptree_head subs ∈ G.rules ' N` premise is the reviewed
`∃ productions, G.rules.lookup N = some productions ∧ productions (subs.map treeHead)`
form. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location

/-- The fringe helper `treesFringe` is `List.flatten` of the children's fringes. -/
theorem treesFringe_eq_flatten {α β loc : Type}
    (trees : List (Flapjack.Misc.Grammar.ParseTree α β loc)) :
    Flapjack.Misc.Grammar.treesFringe trees =
      (trees.map Flapjack.Misc.Grammar.treeFringe).flatten := by
  induction trees with
  | nil => simp [Flapjack.Misc.Grammar.treesFringe]
  | cons tree rest ih => simp [Flapjack.Misc.Grammar.treesFringe, ih]

/-- The location-bearing fringe helper is `List.flatten` of the children's fringes. -/
theorem treesRealFringe_eq_flatten {α β loc : Type}
    (trees : List (Flapjack.Misc.Grammar.ParseTree α β loc)) :
    Flapjack.Misc.Grammar.treesRealFringe trees =
      (trees.map Flapjack.Misc.Grammar.realFringe).flatten := by
  induction trees with
  | nil => simp [Flapjack.Misc.Grammar.treesRealFringe]
  | cons tree rest ih => simp [Flapjack.Misc.Grammar.treesRealFringe, ih]

/-- Original `valid_ptree_mkNd[simp]` (`pegSoundScript.sml:219`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "valid_ptree_mkNd"]
theorem validPtree_mkNd {α β : Type} (G : Flapjack.Misc.Grammar.Grammar α β)
    (N : Sum β Nat) (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.validPtree G (mkNd N subs) ↔
      (∃ productions,
          G.rules.lookup N = some productions ∧
            productions (subs.map Flapjack.Misc.Grammar.treeHead)) ∧
        ∀ pt, pt ∈ subs → Flapjack.Misc.Grammar.validPtree G pt := by
  simp [mkNd, Flapjack.Misc.Grammar.validPtree]

/-- Original `ptree_head_mkNd[simp]` (`pegSoundScript.sml:227`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_head_mkNd"]
theorem treeHead_mkNd {α β : Type} (N : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.treeHead (mkNd N subs) = .nt N := by
  simp [mkNd, Flapjack.Misc.Grammar.treeHead]

/-- Original `ptree_list_loc_SING[simp]` (`pegSoundScript.sml:234`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_list_loc_SING"]
theorem treeListLoc_singleton {α β : Type} (pt : Flapjack.Misc.Grammar.ParseTree α β Locs) :
    Flapjack.Misc.Grammar.treeListLoc [pt] = Flapjack.Misc.Grammar.treeLoc pt := by
  simp [Flapjack.Misc.Grammar.treeListLoc, Flapjack.Misc.Location.mergeListLocs]

/-- Original `ptree_fringemkNd[simp]` (`pegSoundScript.sml:240`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_fringemkNd"]
theorem treeFringe_mkNd {α β : Type} (N : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.treeFringe (mkNd N subs) =
      (subs.map Flapjack.Misc.Grammar.treeFringe).flatten := by
  simp [mkNd, Flapjack.Misc.Grammar.treeFringe, treesFringe_eq_flatten]

/-- Original `valid_locs_mkNd[simp]` (`pegSoundScript.sml:246`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "valid_locs_mkNd"]
theorem validLocs_mkNd {α β : Type} (N : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.validLocs (mkNd N subs) ↔
      ∀ pt, pt ∈ subs → Flapjack.Misc.Grammar.validLocs pt := by
  simp [mkNd, Flapjack.Misc.Grammar.validLocs]

/-- Original `valid_lptree_mkNd[simp]` (`pegSoundScript.sml:260`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "valid_lptree_mkNd"]
theorem validLptree_mkNd {α β : Type} (G : Flapjack.Misc.Grammar.Grammar α β)
    (n : Sum β Nat) (children : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.validLptree G (mkNd n children) ↔
      (∃ productions,
          G.rules.lookup n = some productions ∧
            productions (children.map Flapjack.Misc.Grammar.treeHead)) ∧
        ∀ pt, pt ∈ children → Flapjack.Misc.Grammar.validLptree G pt := by
  simp [Flapjack.Misc.Grammar.validLptree, mkNd, Flapjack.Misc.Grammar.validLocs,
    Flapjack.Misc.Grammar.validPtree]
  constructor
  · rintro ⟨hlocs, hprod, hvalid⟩
    exact ⟨hprod, fun pt hpt => ⟨hlocs pt hpt, hvalid pt hpt⟩⟩
  · rintro ⟨hprod, hall⟩
    exact ⟨fun pt hpt => (hall pt hpt).1, hprod, fun pt hpt => (hall pt hpt).2⟩

/-- Original `real_fringe_mkNd[simp]` (`pegSoundScript.sml:268`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "real_fringe_mkNd"]
theorem realFringe_mkNd {α β : Type} (n : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.realFringe (mkNd n subs) =
      (subs.map Flapjack.Misc.Grammar.realFringe).flatten := by
  simp [mkNd, Flapjack.Misc.Grammar.realFringe, treesRealFringe_eq_flatten]

/-- Original `mkNd_11[simp]` (`pegSoundScript.sml:288`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "mkNd_11"]
theorem mkNd_inj {α β : Type} {n1 n2 : Sum β Nat}
    {sub1 sub2 : List (Flapjack.Misc.Grammar.ParseTree α β Locs)} :
    mkNd n1 sub1 = mkNd n2 sub2 ↔ n1 = n2 ∧ sub1 = sub2 := by
  simp [mkNd]
  rintro rfl _
  rfl

end Flapjack.CakeParser
