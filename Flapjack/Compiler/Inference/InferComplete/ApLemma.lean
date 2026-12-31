module

public import Flapjack.HolRef

@[expose] public section

/-! Application congruence for the completeness proof. -/

namespace Flapjack.Compiler.Inference.InferComplete

/-- Original `ap_lemma` (a `[local]` theorem of `inferCompleteScript.sml`):
applying a function to equal arguments gives equal results. -/
@[hol "cakeml/compiler/inference/proofs/inferCompleteScript.sml" "ap_lemma"]
theorem apLemma {α β : Type} (f : α → β) (x y : α) : x = y → f x = f y := by
  intro h
  exact congrArg f h

end Flapjack.Compiler.Inference.InferComplete
