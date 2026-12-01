import Flapjack.Compiler.Backend.Semantics.ClosProps.AppCallDests
example {α : Type} (A : Set α) (ys : List (Set α)) :
    ⋃₀ {s | s ∈ A :: ys} = A ∪ ⋃₀ {s | s ∈ ys} := by
  ext n
  simp only [Set.mem_sUnion, Set.mem_union, List.mem_cons]
  aesop
