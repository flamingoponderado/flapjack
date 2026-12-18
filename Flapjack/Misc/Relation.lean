module

public import Flapjack.HolRef

@[expose] public section

/-!
# HOL relations `transitive`, `reflexive`, `total` and `O`

Exact ports of `HOL/src/relation/relationScript.sml` `transitive_def` (21-24),
`reflexive_def` (29-31), `total_def` (56-58) and `O_DEF` (1981-1984),
cited in the pinned upstream HOL submodule. HOL relations `'a -> 'a -> bool`
are rendered as `α → α → Prop`, as for `holSorted`.
-/

namespace Flapjack

/-- Exact HOL `transitive_def` (`relationScript.sml:21-24`):
`transitive R = !x y z. R x y /\ R y z ==> R x z`. -/
@[hol "HOL/src/relation/relationScript.sml" "transitive_def"]
def holTransitive {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x y z, R x y ∧ R y z → R x z

/-- Exact HOL `reflexive_def` (`relationScript.sml:29-31`):
`reflexive (R:'a->'a->bool) = !x. R x x`. -/
@[hol "HOL/src/relation/relationScript.sml" "reflexive_def"]
def holReflexive {α : Type} (R : α → α → Prop) : Prop :=
  ∀ x, R x x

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

/-- Exact HOL `RPROD_DEF` (`HOL/src/coretypes/pairScript.sml:850-853`, overloaded
as `###`/`PAIR_REL`): the relational product of two component relations. -/
@[hol "HOL/src/coretypes/pairScript.sml" "RPROD_DEF"]
def relProd {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) :
    α × γ → β × δ → Prop :=
  fun (s, t) (u, v) => R1 s u ∧ R2 t v

/-- Flapjack helper: the relational product on an explicit pair of arguments.
HOL derives this as `PAIR_REL_THM` from `RPROD_DEF`; it is not tagged here. -/
theorem relProd_pair {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop)
    (a : α) (b : γ) (c : β) (d : δ) :
    relProd R1 R2 (a, b) (c, d) ↔ R1 a c ∧ R2 b d :=
  Iff.rfl

/-- HOL `PAIR_REL_SIMP` (`closPropsScript.sml:2284-2290`): a relational product
against a literal pair on either side. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "PAIR_REL_SIMP"]
theorem relProd_simp {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop)
    (n : α × γ) (c : β) (d : δ) (a : α) (b : γ) (m : β × δ) :
    (relProd R1 R2 n (c, d) ↔ ∃ x y, n = (x, y) ∧ R1 x c ∧ R2 y d) ∧
    (relProd R1 R2 (a, b) m ↔ ∃ x y, m = (x, y) ∧ R1 a x ∧ R2 b y) := by
  constructor
  · constructor
    · intro h
      obtain ⟨x, y⟩ := n
      exact ⟨x, y, rfl, h.1, h.2⟩
    · rintro ⟨x, y, rfl, h1, h2⟩
      exact ⟨h1, h2⟩
  · constructor
    · intro h
      obtain ⟨x, y⟩ := m
      exact ⟨x, y, rfl, h.1, h.2⟩
    · rintro ⟨x, y, rfl, h1, h2⟩
      exact ⟨h1, h2⟩

end Flapjack
