module

public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

namespace Flapjack.Translator.Monadic.MonadBase

/-- The getter returns HOL's list carrier; length succeeds and preserves the
entire input state. State, element, and exception types remain independent. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_length_def"]
def arrayLength {state value exception : Type} (getArr : state → List value) :
    M state Nat exception :=
  fun s => (.success (getArr s).length, s)

/-- Original `Marray_length_success` (`ml_monadBaseScript.sml:447`): the length
    accessor succeeds with the array's length and keeps the state. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_length_success"]
theorem arrayLength_success {state value exception : Type}
    (getArr : state → List value) (s : state) (r : Exc Nat exception) (s' : state) :
    (arrayLength getArr s = (r, s')) ↔ r = .success (getArr s).length ∧ s' = s := by
  simp [arrayLength]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

end Flapjack.Translator.Monadic.MonadBase
