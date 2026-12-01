module

public import Flapjack.Misc.List.Size
public import Flapjack.Misc.GeneratedSize
public import Mathlib.Tactic

@[expose] public section

/-!
# Size of a pair list

HOL `cakeml/misc/miscScript.sml:4414 list_size_pair_size_MAP_FST_SND` relates the
generated list size of a pair list, with the pair measure `pair_size f g`, to
the component sizes of the two projections.  The statement needs the list-size
and pair-size renderings (`listSizeHOL`, `pairSizeHOL`) plus `omega`, so it
lives in this small module rather than in `Flapjack/Misc/List/Size.lean`: that
module is imported widely, and pulling `Mathlib.Tactic` into it changes the
simp set seen by unrelated downstream proofs.
-/

namespace Flapjack

/-- Original `list_size_pair_size_MAP_FST_SND`: the size of a pair list with
component measures is the sum of the component sizes of the two projections. -/
@[hol "cakeml/misc/miscScript.sml" "list_size_pair_size_MAP_FST_SND"]
theorem listSizePairSizeMapFstSnd {α β : Type} (f : α → Nat) (g : β → Nat)
    (ls : List (α × β)) :
    listSizeHOL (pairSizeHOL f g) ls =
      listSizeHOL f (ls.map Prod.fst) + listSizeHOL g (ls.map Prod.snd) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      simp only [List.map_cons, listSizeHOL, pairSizeHOL, ih]
      omega

end Flapjack
