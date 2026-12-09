module

public import Flapjack.Compiler.Backend.SourceToFlat.Eliminate

@[expose] public section

/-! backendProofScript.sml: the source_to_flat stages leave the pattern
configuration untouched. -/
namespace Flapjack.Compiler.Backend.BackendProof

open Flapjack

/-- HOL `source_compile_pattern_cfg` (`backendProofScript.sml:394-402`): both the
    full and the incremental source-to-flat compilation return the incoming
    pattern configuration unchanged, since they only update `next` and `envs`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "source_compile_pattern_cfg"]
theorem sourceCompile_patternCfg (c : SourceToFlat.Config) (p : List AstHOL.Dec)
    (c' : SourceToFlat.Config) (p' : List FlatLang.Exp) (envId : Nat × Nat) :
    (SourceToFlat.compileTotal c p = (c', p') → c'.patternCfg = c.patternCfg) ∧
    (SourceToFlat.incCompile envId c p = (c', p') → c'.patternCfg = c.patternCfg) := by
  constructor
  · intro h
    have hc : c' = (SourceToFlat.compileTotal c p).1 := by rw [h]
    rw [hc]
    simp [SourceToFlat.compileTotal, SourceToFlat.compileProg]
  · intro h
    have hc : c' = (SourceToFlat.incCompile envId c p).1 := by rw [h]
    rw [hc]
    simp [SourceToFlat.incCompile, SourceToFlat.incCompileProg]

end Flapjack.Compiler.Backend.BackendProof
