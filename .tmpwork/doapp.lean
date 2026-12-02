import Flapjack

namespace Flapjack.SemanticPrimitivesHOL

theorem doApp_type_error {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (result : Store Value × HolFfiState σ) (reason : Abort)
    (h : doApp state op values = some (result, .err (.abort reason))) :
    result = state := by
  cases op <;> cases values <;> simp_all [doApp]

end Flapjack.SemanticPrimitivesHOL
