module

public import Flapjack.Misc.BasicFacts
public import Flapjack.FiniteMap.Toto

@[expose] public section

/-!
# HOL `sum_cmp`

Exact port of `sum_cmp_def` (`cakeml/misc/miscScript.sml:4437-4448`). HOL's
`ordering` datatype (`Less`/`Equal`/`Greater`) is rendered as Lean's core
`Ordering` (`.lt`/`.eq`/`.gt`), following `Flapjack/Misc/BalancedMap/Core.lean`.
-/

namespace Flapjack

/-- Exact HOL `sum_cmp_def`:
`sum_cmp c1 c2 x1 x2` compares two sums by dispatching on their constructors,
using `c1` for `INL`/`INL` and `c2` for `INR`/`INR`, with `LESS` for `INL`/`INR`
and `GREATER` for `INR`/`INL`. The typed capture shows four independent type
variables `α β γ δ` (`c1 : α -> β -> ordering`, `c2 : γ -> δ -> ordering`,
`x1 : α + γ`, `x2 : β + δ`). -/
@[hol "cakeml/misc/miscScript.sml" "sum_cmp_def"]
def sumCmp {α β γ δ : Type} (c1 : α → β → Ordering) (c2 : γ → δ → Ordering)
    (x1 : Sum α γ) (x2 : Sum β δ) : Ordering :=
  match x1, x2 with
  | .inl n1, .inl n2 => c1 n1 n2
  | .inl _, .inr _ => .lt
  | .inr _, .inl _ => .gt
  | .inr n1, .inr n2 => c2 n1 n2

/-- Original `TotOrd_sum`: a sum comparator built from two total orders is a
    total order. Length note: about 2.3x the 8-line HOL proof; the extra lines
    are the explicit constructor case splits on the two sum arguments that
    HOL's `AllCaseEqs()` and `FORALL_SUM` collapse. -/
@[hol "cakeml/misc/miscScript.sml" "TotOrd_sum"]
theorem totOrd_sumCmp {α β : Type} (c1 : α → α → Ordering) (c2 : β → β → Ordering)
    (orders : Flapjack.FiniteMap.Toto.totOrd c1 ∧
      Flapjack.FiniteMap.Toto.totOrd c2) :
    Flapjack.FiniteMap.Toto.totOrd (sumCmp c1 c2) := by
  obtain ⟨h1, h2⟩ := orders
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    cases x
    all_goals cases y
    all_goals simp [sumCmp, h1.1, h2.1]
  · intro x y
    cases x
    all_goals cases y
    all_goals simp [sumCmp, h1.2.1, h2.2.1]
  · intro x y z h
    obtain ⟨hxy, hyz⟩ := h
    cases x
    all_goals cases y
    all_goals cases z
    all_goals first
      | exact h1.2.2 _ _ _ ⟨hxy, hyz⟩
      | exact h2.2.2 _ _ _ ⟨hxy, hyz⟩
      | simp_all [sumCmp]

end Flapjack
