module

public import Flapjack.Pancake.Proofs.WordConvs.WordSimpLabels.Sequence

@[expose] public section

namespace Flapjack.WordConvs

example {width : Nat} [NeZero width] (q1 q2 : WordLangProgHOL (BitVec width)) :
    sizeOf q2 < sizeOf (WordLangProgHOL.seq q1 q2) := by
  simp
  omega

end Flapjack.WordConvs
