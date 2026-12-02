import Flapjack.Compiler.Backend.ClosKnown.Merge
namespace Flapjack.Compiler.Backend.ClosKnown

theorem mergeAltTest (x y : ValApprox) : mergeHOL x y = mergeTup (x, y) := by
  apply mergeHOL.induct
    (motive1 := fun x y => mergeHOL x y = mergeTup (x, y))
    (motive2 := fun xs ys => mergeListHOL xs ys = mergeTupZip xs ys)
  · intro y
    simp [mergeHOL, mergeTup]
  · intro x h
    simp only [mergeHOL, mergeTup]
  · intro tag xs tag₂ ys h ih
    simp only [mergeHOL, mergeTup, if_pos h]
    rw [ih]
  · intro tag xs tag₂ ys h
    simp only [mergeHOL, mergeTup, if_neg h]
  · intro loc arity loc₂ arity₂ h
    simp only [mergeHOL, mergeTup, if_pos h]
  · intro loc arity loc₂ arity₂ h
    simp only [mergeHOL, mergeTup, if_neg h]
  · intro loc arity body size loc₂ arity₂ body₂ size₂ h
    simp only [mergeHOL, mergeTup, if_pos h]
  · intro loc arity body size loc₂ arity₂ body₂ size₂ h
    simp only [mergeHOL, mergeTup, if_neg h]
  · intro x y h
    simp only [mergeHOL, mergeTup, if_pos h]
  · intro x y h
    simp only [mergeHOL, mergeTup, if_neg h]
  · intro x x_1 h1 h2 h3 h4 h5 h6
    cases x <;> cases x_1 <;> simp [mergeHOL, mergeTup]
    exfalso
    exact h3 _ _ _ _ rfl rfl
  · intro x xs y ys ih1 ih2
    simp only [mergeListHOL, mergeTupZip]
    rw [ih1, ih2]
  · intro x x_1 h
    cases x <;> cases x_1 <;> simp [mergeListHOL, mergeTupZip]
    exfalso
    exact h _ _ _ _ rfl rfl

end Flapjack.Compiler.Backend.ClosKnown
