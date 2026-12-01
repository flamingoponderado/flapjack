import Mathlib.Data.Set.Defs
import Flapjack.Misc.Sptree
open Flapjack
example {α : Type} (A B : Spt α) : (sptDomain A : Set Nat) ⊆ (sptDomain B : Set Nat) ∪ ({3} : Set Nat) := by
  intro x hx
  simp only [Set.mem_union, Set.mem_singleton_iff]
  exact Or.inl hx
