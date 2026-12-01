import Flapjack.SemanticPrimitivesHOL.PatternMatch
import Mathlib.Data.List.Basic

namespace Scratch

open Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.AstHOL

private theorem canPmatchAll_cons (envC : Namespace ModN ConN (Nat × Stamp))
    (refs : Store Value) (p : Pat) (ps : List Pat) (v : Value) :
    canPmatchAll envC refs (p :: ps) v = true ↔
      (pmatch envC refs p v [] ≠ .typeError ∧ canPmatchAll envC refs ps v = true) := by
  simp only [canPmatchAll, List.all_cons]
  cases pmatch envC refs p v [] with
  | noMatch => simp
  | typeError => simp
  | «match» bindings => simp

example (envC : Namespace ModN ConN (Nat × Stamp)) (refs : Store Value)
    (ps : List Pat) (v : Value) :
    canPmatchAll envC refs ps v = true ↔ ∀ p ∈ ps, pmatch envC refs p v [] ≠ .typeError := by
  induction ps with
  | nil => simp [canPmatchAll]
  | cons p ps ih =>
    rw [canPmatchAll_cons]
    simp [ih, List.mem_cons]

end Scratch
