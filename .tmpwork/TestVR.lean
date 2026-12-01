module

public import Flapjack.Compiler.Backend.SourceToFlat.Proofs.ValueRelCases
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.SourceToFlat
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Compiler.Backend.BackendCommon

example :
    (∀ (v : FlatSem.Value) (l : Lit) (genv : GlobalEnv),
      ValueRel genv (.litv l) v ↔ v = .litv l) ∧
    (∀ (v : FlatSem.Value) (l : Nat) (genv : GlobalEnv) (b : Bool),
      ValueRel genv (.loc b l) v ↔ v = .loc b (l + 1)) ∧
    (∀ (v : FlatSem.Value) (id : Nat × Nat) (genv : GlobalEnv) (e : SemEnv Value),
      ValueRel genv (.env e id) v ↔ False) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)

end Flapjack.Compiler.Backend.SourceToFlat
