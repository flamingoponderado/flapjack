import Flapjack.Misc.Anub
open Flapjack
example {α : Type} (b y : List α) : {q | q ∈ b} ⊆ {q | q ∈ y} := by
  intro q hq
  exact hq
example {α : Type} (b y : List α) : SetLike.subset {q | q ∈ b} {q | q ∈ y} := by
  intro q hq
  exact hq
example {α : Type} (b y : List α) : ∀ q, q ∈ b → q ∈ y := by
  intro q hq
  exact hq
