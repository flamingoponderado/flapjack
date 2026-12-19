module

public import Flapjack.CakeParser.Tokens
public import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

@[expose] public section

/-! Operator classes from CakeML's concrete grammar. -/
namespace Flapjack.CakeParser.Grammar
open Flapjack.Basis.Pure.MlString

/-- Multiplicative operator spelling. -/
@[hol "cakeml/semantics/gramScript.sml" "validMultSym_def"]
def validMultSym : List HolChar → Bool
  | c :: _ => c == 47 || c == 42 || c == 37 || c == 38
  | [] => false

/-- Additive operator spelling. -/
@[hol "cakeml/semantics/gramScript.sml" "validAddSym_def"]
def validAddSym : List HolChar → Bool
  | c :: rest => c == 43 || c == 45 || c == 94 || (c == 124 && !rest.isEmpty)
  | [] => false

/-- Additive operator spelling used by the first-order PEG; the same
computation as `validAddSym`, spelled with the source's case analysis. -/
@[hol "cakeml/compiler/parsing/pegexec_cml_foScript.sml" "validAddSym_alt_def"]
def validAddSymAlt : List HolChar → Bool
  | [] => false
  | c :: rest => c == 43 || c == 45 || c == 94 || (c == 124 && !rest.isEmpty)

/-- Relational operator spelling. -/
@[hol "cakeml/semantics/gramScript.sml" "validRelSym_def"]
def validRelSym : List HolChar → Bool
  | c :: rest => c == 60 || c == 62 || (!rest.isEmpty && (c == 61 || c == 126))
  | [] => false

/-- List operator spelling, excluding assignment. -/
@[hol "cakeml/semantics/gramScript.sml" "validListSym_def"]
def validListSym (s : List HolChar) : Bool :=
  match s with
  | c :: rest => c == 64 || (c == 58 && !rest.isEmpty && s != [58, 61])
  | [] => false

/-- Prefix operator spelling. -/
@[hol "cakeml/semantics/gramScript.sml" "validPrefixSym_def"]
def validPrefixSym (s : List HolChar) : Bool :=
  s == [126] || match s with | c :: _ => c == 33 || c == 63 | [] => false

/-- Original `disjneq`: a disequality is equivalent to the implication from the
    equality. -/
@[hol "cakeml/semantics/gramScript.sml" "disjneq"]
theorem disjneq {α : Type} (x y : α) (P : Prop) : x ≠ y ∨ P ↔ (x = y → P) := by
  constructor
  · rintro (hne | hP) heq
    · exact absurd heq hne
    · exact hP
  · intro h
    by_cases hxy : x = y
    · exact Or.inr (h hxy)
    · exact Or.inl hxy

/-- Original `validSym_incompatibility`: the five operator classes are pairwise
    incompatible on the same character list. -/
@[hol "cakeml/semantics/gramScript.sml" "validSym_incompatibility"]
theorem validSym_incompatibility (s : List HolChar) :
    ¬(validAddSym s ∧ validRelSym s) ∧
    ¬(validAddSym s ∧ validListSym s) ∧
    ¬(validAddSym s ∧ validPrefixSym s) ∧
    ¬(validAddSym s ∧ validMultSym s) ∧
    ¬(validRelSym s ∧ validListSym s) ∧
    ¬(validRelSym s ∧ validPrefixSym s) ∧
    ¬(validRelSym s ∧ validMultSym s) ∧
    ¬(validListSym s ∧ validPrefixSym s) ∧
    ¬(validListSym s ∧ validMultSym s) ∧
    ¬(validPrefixSym s ∧ validMultSym s) := by
  cases s with
  | nil => simp [validAddSym, validRelSym, validListSym, validPrefixSym, validMultSym]
  | cons c rest =>
    cases rest with
    | nil =>
      simp [validAddSym, validRelSym, validListSym, validPrefixSym, validMultSym]
      simp only [BitVec.toNat_eq, BitVec.toNat_ofNat]
      omega
    | cons d ds =>
      by_cases hds : ds = []
      · simp [hds, validAddSym, validRelSym, validListSym, validPrefixSym, validMultSym]
        simp only [BitVec.toNat_eq, BitVec.toNat_ofNat]
        omega
      · simp [hds, validAddSym, validRelSym, validListSym, validPrefixSym, validMultSym]
        simp only [BitVec.toNat_eq, BitVec.toNat_ofNat]
        omega

end Flapjack.CakeParser.Grammar
