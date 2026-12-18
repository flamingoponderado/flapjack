module

public import Flapjack.Misc.FiniteMapApply

@[expose] public section

/-!
# HOL `GSPEC` and `GSPEC_o` (`cakeml/misc/miscScript.sml:2325`)

HOL's `GSPEC f` builds a set from a function into pairs: it collects the first
components whose pair carries a true flag.  `GSPEC_o` records that composing it
with `g` on the right is the same set builder read through `g`.
-/

namespace Flapjack

/-- HOL `GSPEC` (`HOL/src/pred_set/src/pred_setScript.sml`): the set of first
    components of the pairs `f y` whose flag is true.  HOL-stdlib
    infrastructure with no CakeML declaration of its own, so untagged. -/
def holGspec {α γ : Type} (f : γ → α × Bool) : α → Prop :=
  fun x => ∃ y, f y = (x, true)

/-- HOL `GSPEC_o` (`cakeml/misc/miscScript.sml:2325`): composing `GSPEC f` with
    `g` on the right is the same set builder read through `g`, keeping HOL's
    pair order `(g x, T) = f y`. -/
@[hol "cakeml/misc/miscScript.sml" "GSPEC_o"]
theorem holGspecComp {α β γ : Type} (f : γ → α × Bool) (g : β → α) :
    (fun x => holGspec f (g x)) = fun x => ∃ y, (g x, true) = f y := by
  funext x
  exact propext (exists_congr fun y => eq_comm)

end Flapjack
