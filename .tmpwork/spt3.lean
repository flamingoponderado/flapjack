import Flapjack.Misc.Sptree
namespace Flapjack
example {α : Type} (t : Spt α) :
    (sptDomain t = fun _ => False) ↔ ∀ k, sptLookup k t = none := by
  simp [sptDomain, funext_iff, Option.isSome_iff_exists]
end Flapjack
