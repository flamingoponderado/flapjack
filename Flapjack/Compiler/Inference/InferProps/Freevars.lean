module

public import Flapjack.TypeSystemHOL.Environments

@[expose] public section

/-! Free-variable bounds used by inference completeness. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString

mutual
/-- Adding permitted type-variable names preserves a free-variable check. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_freevars_more"]
theorem checkFreevarsMore (bound : Nat) (names : List MlString) (t : SemanticT) :
    checkFreevars bound names t = true → ∀ names',
      (∀ name ∈ names, name ∈ names') → checkFreevars bound names' t = true := by
  intro checked names' included
  cases t with
  | var name =>
    have member : name ∈ names := by simpa [checkFreevars] using checked
    simpa [checkFreevars] using included name member
  | varDb n => simpa [checkFreevars] using checked
  | app ts id =>
    have all : checkFreevarsList bound names ts = true := by simpa [checkFreevars] using checked
    simpa [checkFreevars] using checkFreevarsListMore bound names ts all names' included
termination_by sizeOf t

/-- List recursion for the source type induction. -/
private theorem checkFreevarsListMore (bound : Nat) (names : List MlString) (ts : List SemanticT) :
    checkFreevarsList bound names ts = true → ∀ names',
      (∀ name ∈ names, name ∈ names') → checkFreevarsList bound names' ts = true := by
  intro checked names' included
  cases ts with
  | nil => simp [checkFreevarsList]
  | cons t ts =>
    simp only [checkFreevarsList, Bool.and_eq_true] at checked ⊢
    exact ⟨checkFreevarsMore bound names t checked.1 names' included,
      checkFreevarsListMore bound names ts checked.2 names' included⟩
termination_by sizeOf ts
end

mutual
/-- Prepending or appending further names keeps a free-variable check valid. -/
private theorem checkFreevarsMoreAppendType (t : SemanticT) (bound : Nat)
    (fvs1 fvs2 : List MlString) :
    checkFreevars bound fvs1 t = true →
      checkFreevars bound (fvs2 ++ fvs1) t = true ∧
        checkFreevars bound (fvs1 ++ fvs2) t = true := by
  intro checked
  cases t with
  | var name =>
    have member : name ∈ fvs1 := by simpa [checkFreevars] using checked
    constructor
    · simpa [checkFreevars] using List.mem_append.mpr (Or.inr member)
    · simpa [checkFreevars] using List.mem_append.mpr (Or.inl member)
  | varDb n =>
    have bound' : n < bound := by simpa [checkFreevars] using checked
    constructor
    all_goals simpa [checkFreevars] using bound'
  | app ts id =>
    have all : checkFreevarsList bound fvs1 ts = true := by
      simpa [checkFreevars] using checked
    simpa [checkFreevars] using checkFreevarsMoreAppendList ts bound fvs1 fvs2 all
termination_by sizeOf t

/-- List recursion for the appended-names free-variable check. -/
private theorem checkFreevarsMoreAppendList (ts : List SemanticT) (bound : Nat)
    (fvs1 fvs2 : List MlString) :
    checkFreevarsList bound fvs1 ts = true →
      checkFreevarsList bound (fvs2 ++ fvs1) ts = true ∧
        checkFreevarsList bound (fvs1 ++ fvs2) ts = true := by
  intro checked
  cases ts with
  | nil => simp [checkFreevarsList]
  | cons t ts =>
    simp only [checkFreevarsList, Bool.and_eq_true] at checked
    have ht := checkFreevarsMoreAppendType t bound fvs1 fvs2 checked.1
    have hs := checkFreevarsMoreAppendList ts bound fvs1 fvs2 checked.2
    simp only [checkFreevarsList, Bool.and_eq_true]
    exact ⟨⟨ht.1, hs.1⟩, ⟨ht.2, hs.2⟩⟩
termination_by sizeOf ts
end

/-- Original `check_freevars_more_append` (`inferPropsScript.sml:3170`), a
    `[local]` theorem: adding names on either side preserves the check. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_freevars_more_append"]
theorem checkFreevarsMoreAppend :
    (∀ (t : SemanticT) (bound : Nat) (fvs1 fvs2 : List MlString),
      checkFreevars bound fvs1 t = true →
        checkFreevars bound (fvs2 ++ fvs1) t = true ∧
          checkFreevars bound (fvs1 ++ fvs2) t = true) ∧
    (∀ (ts : List SemanticT) (bound : Nat) (fvs1 fvs2 : List MlString),
      checkFreevarsList bound fvs1 ts = true →
        checkFreevarsList bound (fvs2 ++ fvs1) ts = true ∧
          checkFreevarsList bound (fvs1 ++ fvs2) ts = true) :=
  ⟨checkFreevarsMoreAppendType, checkFreevarsMoreAppendList⟩

end Flapjack.Compiler.Inference.InferProps
