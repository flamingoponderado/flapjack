module

public import Flapjack.Compiler.Backend.ClosLang.GeneratedSize

@[expose] public section

/-!
# HOL `exp3_size` (`cakeml/compiler/backend/semantics/closPropsScript.sml`)

HOL's datatype-generated `exp3_size`, the size of an expression list, satisfies
`exp3_size xs = LENGTH xs + SUM (MAP exp_size xs)`.  Lean's `expListSizeHOL` is
the reviewed rendering of `exp3_size` (`ClosLang/GeneratedSize.lean`), so the
theorem is the same equation over it.
-/

namespace Flapjack.Compiler.Backend.ClosLang

/-- Original `exp3_size` (`closPropsScript.sml`): the generated list size is the
    length plus the sum of the element sizes. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "exp3_size"]
theorem expListSizeHOL_eq (es : List Exp) :
    expListSizeHOL es = es.length + (es.map expSizeHOL).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [expListSizeHOL, List.length_cons, List.map_cons, List.sum_cons]
      omega

end Flapjack.Compiler.Backend.ClosLang
