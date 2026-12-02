import Flapjack.SemanticPrimitivesHOL.ApplyNumeric
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.Basis.Pure.MlString

namespace Flapjack.SemanticPrimitivesProps
open Flapjack.SemanticPrimitivesHOL

example {σ : Type} (s : Store Value × HolFfiState σ) (op : Op) (es : List Value)
    (x : Store Value × HolFfiState σ) (a : Abort) :
    doApp s op es = some (x, .err (.abort a)) → x = s := by
  intro h
  cases op
  all_goals simp_all [doApp, doAppNumericCore, doAppBasic]
end Flapjack.SemanticPrimitivesProps
