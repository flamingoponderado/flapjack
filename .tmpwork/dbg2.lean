import Flapjack.Compiler.Backend.ClosKnown.Merge
namespace Flapjack.Compiler.Backend.ClosKnown
example (tag : Nat) (xs : List ValApprox) (tag₂ : Nat) (ys : List ValApprox)
    (h : (xs.length == ys.length && tag == tag₂) = true) :
    mergeHOL (.tuple tag xs) (.tuple tag₂ ys) = mergeTup (.tuple tag xs, .tuple tag₂ ys) := by
  simp only [mergeHOL, mergeTup, if_pos h]
end Flapjack.Compiler.Backend.ClosKnown
