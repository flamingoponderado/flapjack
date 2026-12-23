module

public import Flapjack.HolRef

@[expose] public section

/-!
# HOL `sum_num`: `SUM`

Counterpart of the pinned `HOL/src/n-bit/sum_numScript.sml` finite natural sum.
-/

namespace Flapjack

/-- Exact HOL `SUM_def` (`sum_numScript.sml:143-146`):
`SUM 0 f = 0` and `SUM (SUC m) f = SUM m f + f m`. -/
@[hol "HOL/src/n-bit/sum_numScript.sml" "SUM_def"]
def holSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => holSum m f + f m

end Flapjack
