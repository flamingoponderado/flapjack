import Mathlib.Data.Set.Defs
import Flapjack.Misc.Sptree
open Flapjack
def sptDomainSet {α : Type} (tree : Spt α) : Set Nat := sptDomain tree
example {α : Type} (A B : Spt α) (n : Nat) : sptDomainSet A ⊆ sptDomainSet B ∪ ({n} : Set Nat) := by
  intro x hx
  show x ∈ sptDomainSet B ∨ x = n
  exact Or.inl hx
example {α : Type} (A B : Spt α) (n : Nat) : sptDomainSet A ⊆ sptDomainSet B ∪ (match some n with | none => (∅ : Set Nat) | some m => ({m} : Set Nat)) := by
  intro x hx
  show x ∈ sptDomainSet B ∨ (match some n with | none => (∅ : Set Nat) | some m => ({m} : Set Nat)) x
  exact Or.inr rfl
