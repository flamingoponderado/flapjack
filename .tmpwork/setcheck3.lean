import Mathlib.Data.Set.Defs
import Flapjack.Misc.Sptree
open Flapjack
def sptDomainSet {α : Type} (tree : Spt α) : Set Nat := sptDomain tree
example {α : Type} (A B : Spt α) : sptDomainSet A ⊆ sptDomainSet B ∪ ({3} : Set Nat) := by
  intro x hx
  exact Or.inl hx
