import Flapjack.EvaluateProps.Length

namespace Scratch2

open Flapjack Flapjack.SemanticPrimitivesHOL Flapjack.AstHOL Flapjack.EvaluateHOL

theorem test_cons {σ : Type} (st : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (rest : List AstHOL.Exp) :
    evaluate st env (expr :: rest) = evaluate st env (expr :: rest) := rfl

example {σ : Type} (st : State σ) (env : SemEnv Value) (first : AstHOL.Exp)
    (rest ys : List AstHOL.Exp) :
    evaluate st env ((first :: rest) ++ ys) = evaluate st env (first :: (rest ++ ys)) := by
  conv => lhs; rw [test_cons]
  rfl

end Scratch2
