module

public import Flapjack.Compiler.Backend.WordToStack.Proofs.SupportLemmas
import Aesop

@[expose] public section

namespace Flapjack.WordToStackProofs

theorem test_alookup {α β : Type} (l : List (α × β)) (q : α) (r : β)
    (hd : (l.map Prod.fst).Nodup) :
    keyLookup l q = some r ↔ (q, r) ∈ l := by
  induction l with
  | nil => aesop
  | cons entry l ih => aesop

end Flapjack.WordToStackProofs
