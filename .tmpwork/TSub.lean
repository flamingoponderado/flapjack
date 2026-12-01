import Flapjack

open Flapjack
namespace Flapjack

example (c : Prop) (h1 h2 : Decidable c) : h1 = h2 := Subsingleton.elim _ _

example {α : Type} (c : Prop) (h1 h2 : Decidable c) (a b : α) :
    @ite α c h1 a b = @ite α c h2 a b := by
  rw [Subsingleton.elim h1 h2]

end Flapjack
