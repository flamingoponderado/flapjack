module

public import Flapjack.Compiler.Backend.SourceToFlat.Proofs.ValueRelCases
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.SourceToFlat
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Compiler.Backend.BackendCommon

example :
    (∀ (vs : List Value) (v : FlatSem.Value) (genv : GlobalEnv) (cn : Option Stamp),
      ValueRel genv (.conv cn vs) v ↔
        (∃ cn' cn'' vs'', cn = some cn' ∧ v = .conv (some cn'') vs'' ∧
          List.Forall₂ (ValueRel genv) vs vs'' ∧ genv.c.lookup (cn'', vs.length) = some cn') ∨
        ∃ vs'', cn = none ∧ v = .conv none vs'' ∧ List.Forall₂ (ValueRel genv) vs vs'') ∧
    (∀ (vs : List Value) (v : FlatSem.Value) (genv : GlobalEnv),
      ValueRel genv (.vectorv vs) v ↔ ∃ vs'', v = .vectorv vs'' ∧ List.Forall₂ (ValueRel genv) vs vs'') := by
  refine ⟨?_, ?_⟩
  all_goals aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
    (add safe [valueListRel_iff, valueRel_constructor, valueRel_tuple, valueRel_vector])

end Flapjack.Compiler.Backend.SourceToFlat
