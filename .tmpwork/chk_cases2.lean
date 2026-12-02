import Flapjack.SemanticPrimitivesHOL.PatternMatch
open Flapjack.AstHOL Flapjack.NamespaceHOL Flapjack.SemanticPrimitivesHOL

example (cenv : Namespace ModN ConN (Nat × Stamp)) (s : Store Value) (p : Pat) :
    ∀ (value : Value) (env : List (VarN × Value)), True := by
  apply pmatch.induct cenv s
    (motive1 := fun pattern value env => True)
    (motive2 := fun patterns values env => True)
  case case2 value env name =>
    trace_state
    trivial
  all_goals trivial
