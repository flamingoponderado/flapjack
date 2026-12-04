module

public import Flapjack.HolRef

@[expose] public section

/-!
# HOL relations `transitive`, `total` and `O`

Exact ports of `HOL/src/relation/relationScript.sml` `transitive_def` (21-24),
`total_def` (56-58) and `O_DEF` (1981-1984),
cited in the pinned upstream HOL submodule. HOL relations `'a -> 'a -> bool`
are rendered as `α → α → Prop`, as for `holSorted`.
-/

namespace Flapjack

/-- Exact HOL `transitive_def` (`relationScript.sml:21-24`):
`transitive R = !x y z. R x y /\ R y z ==> R x z`. -/
@[hol "HOL/src/relation/relationScript.sml" "transitive_def"]
def holTransitive {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y ∧ R y z → R x z

/-- Exact HOL `total_def` (`relationScript.sml:56-58`):
`total R = !x y. R x y \/ R y x`. -/
@[hol "HOL/src/relation/relationScript.sml" "total_def"]
def holTotal {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y, R x y ∨ R y x

/-- Exact HOL `O_DEF` (`relationScript.sml:1981-1984`):
`(R1 O R2) x z = ?y. R2 x y /\ R1 y z`.  HOL writes the composition
infixr at precedence 800 as `∘ᵣ`. -/
@[hol "HOL/src/relation/relationScript.sml" "O_DEF"]
def relComp {η θ κ : Type} (R1 : θ → κ → Prop) (R2 : η → θ → Prop)
    (x : η) (z : κ) : Prop :=
  ∃ y : θ, R2 x y ∧ R1 y z

end Flapjack
