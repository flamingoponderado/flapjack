module

public import Flapjack.Compiler.Backend.ClosKnown.Config

@[expose] public section

/-! Source-shaped total approximation merging. The list helper implements the
pairwise traversal used by HOL’s MAP2; it is called on equal-length lists. -/
namespace Flapjack.Compiler.Backend.ClosKnown

mutual
/-- Merge approximations with the source’s constructor and equality tests. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "merge_def" 278]
def mergeHOL : ValApprox → ValApprox → ValApprox
  | .impossible, y => y
  | x, .impossible => x
  | .tuple tag xs, .tuple tag₂ ys =>
      if xs.length == ys.length && tag == tag₂ then
        .tuple tag (mergeListHOL xs ys)
      else .other
  | .closNoInline loc arity, .closNoInline loc₂ arity₂ =>
      if loc == loc₂ && arity == arity₂ then .closNoInline loc arity else .other
  | .clos loc arity body size, .clos loc₂ arity₂ body₂ size₂ =>
      if loc == loc₂ && arity == arity₂ && body == body₂ && size == size₂ then
        .clos loc arity body size
      else .other
  | .int x, .int y => if x == y then .int x else .other
  | _, _ => .other
termination_by a _ => sizeOf a
decreasing_by all_goals simp_wf <;> omega

/-- Pairwise merge, used only after the input lengths agree. -/
def mergeListHOL : List ValApprox → List ValApprox → List ValApprox
  | x :: xs, y :: ys => mergeHOL x y :: mergeListHOL xs ys
  | _, _ => []
termination_by xs _ => sizeOf xs
decreasing_by all_goals simp_wf <;> omega
end

/-- The helper traverses the paired elements in the same order as source MAP2.
It is Flapjack infrastructure for the representation of the recursive call. -/
theorem mergeListHOL_eq_zip (xs ys : List ValApprox) :
    mergeListHOL xs ys = (xs.zip ys).map (fun (x, y) => mergeHOL x y) := by
  induction xs generalizing ys with
  | nil => simp [mergeListHOL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeListHOL]
    | cons y ys => simp [mergeListHOL, ih]

/- Original `merge_tup_def`: merge a pair of approximations, recursing through
`ZIP` so each tuple element is merged as a pair. -/
mutual
/-- Original `merge_tup_def`. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "merge_tup_def" 298]
def mergeTup : ValApprox × ValApprox → ValApprox
  | (.impossible, y) => y
  | (x, .impossible) => x
  | (.tuple tag xs, .tuple tag₂ ys) =>
      if xs.length == ys.length && tag == tag₂ then
        .tuple tag (mergeTupZip xs ys)
      else .other
  | (.closNoInline loc arity, .closNoInline loc₂ arity₂) =>
      if loc == loc₂ && arity == arity₂ then .closNoInline loc arity else .other
  | (.clos loc arity body size, .clos loc₂ arity₂ body₂ size₂) =>
      if loc == loc₂ && arity == arity₂ && body == body₂ && size == size₂ then
        .clos loc arity body size
      else .other
  | (.int x, .int y) => if x == y then .int x else .other
  | (_, _) => .other
termination_by p => sizeOf p.1 + sizeOf p.2
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Pairwise merge of `ZIP`-style pairs, the rendering of
`MAP merge_tup (ZIP (xs, ys))`; it truncates at the shorter list. -/
def mergeTupZip : List ValApprox → List ValApprox → List ValApprox
  | x :: xs, y :: ys => mergeTup (x, y) :: mergeTupZip xs ys
  | _, _ => []
termination_by xs ys => sizeOf xs + sizeOf ys
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Original `merge_alt`: merging a pair is the same as merging the two
approximations, since the tuple recursion agrees on equal-length lists. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "merge_alt"]
theorem mergeAlt (x y : ValApprox) : mergeHOL x y = mergeTup (x, y) := by
  apply mergeHOL.induct
    (motive1 := fun x y => mergeHOL x y = mergeTup (x, y))
    (motive2 := fun xs ys => mergeListHOL xs ys = mergeTupZip xs ys)
  · intro y
    simp [mergeHOL, mergeTup]
  · intro x h
    simp only [mergeHOL, mergeTup]
  · intro tag xs tag₂ ys h ih
    simp only [mergeHOL, mergeTup, ite_eq_left h]
    rw [ih]
  · intro tag xs tag₂ ys h
    simp only [mergeHOL, mergeTup, ite_eq_right h]
  · intro loc arity loc₂ arity₂ h
    simp only [mergeHOL, mergeTup, ite_eq_left h]
  · intro loc arity loc₂ arity₂ h
    simp only [mergeHOL, mergeTup, ite_eq_right h]
  · intro loc arity body size loc₂ arity₂ body₂ size₂ h
    simp only [mergeHOL, mergeTup, ite_eq_left h]
  · intro loc arity body size loc₂ arity₂ body₂ size₂ h
    simp only [mergeHOL, mergeTup, ite_eq_right h]
  · intro x y h
    simp only [mergeHOL, mergeTup, ite_eq_left h]
  · intro x y h
    simp only [mergeHOL, mergeTup, ite_eq_right h]
  · intro x x_1 h1 h2 h3 h4 h5 h6
    cases x
    all_goals cases x_1
    all_goals simp [mergeHOL, mergeTup]
    exfalso
    exact h3 _ _ _ _ rfl rfl
  · intro x xs y ys ih1 ih2
    simp only [mergeListHOL, mergeTupZip]
    rw [ih1, ih2]
  · intro x x_1 h
    cases x
    all_goals cases x_1
    all_goals simp [mergeListHOL, mergeTupZip]
    exfalso
    exact h _ _ _ _ rfl rfl

end Flapjack.Compiler.Backend.ClosKnown
