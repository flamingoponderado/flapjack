import Flapjack.Misc.Sptree
namespace Flapjack
example {α : Type} (t : Spt α) (h : ¬ ∀ k, sptLookup k t = none) :
    ∃ k, sptLookup k t ≠ none := by
  exact Classical.not_forall.mp h
end Flapjack
