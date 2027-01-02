module

public import Flapjack.Compiler.Backend.BvlInline.LetOp
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Structural properties of the BVL let-operation traversal. -/
namespace Flapjack.Compiler.Backend.BvlInline.Proofs
open Bvl

/-- The source list traversal preserves the number of expressions. -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "LENGTH_let_op"]
theorem lengthLetOp (expressions : List Exp) : (letOp expressions).length = expressions.length := by
  induction expressions with
  | nil => simp [letOp, letOpList]
  | cons head tail ih => simpa [letOp, letOpList] using ih

/-- A singleton result is exactly the singleton containing its HOL head. -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "HD_let_op"]
theorem headLetOp (expression : Exp) :
    [@Flapjack.holHd Exp ⟨.var 0⟩ (letOp [expression])] = letOp [expression] := by
  simp [letOp, letOpList, Flapjack.holHd]

/-- The singleton optimization selects HOL's head of the singleton let-op
traversal. Length note: HOL 4 lines; Lean 9 lines (about 2.3x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "let_op_sing_thm"]
theorem let_op_sing_thm (x : Exp) :
    letOpSing x = @Flapjack.holHd Exp ⟨.var 0⟩ (letOp [x]) := by
  have h := headLetOp x
  cases hL : letOp [x] with
  | nil =>
    rw [hL] at h
    simp [Flapjack.holHd] at h
  | cons result rest =>
    simp [letOpSing, hL, Flapjack.holHd]

end Flapjack.Compiler.Backend.BvlInline.Proofs
