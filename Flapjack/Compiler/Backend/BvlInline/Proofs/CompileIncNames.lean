module

public import Flapjack.Compiler.Backend.BviInline.Proofs.CodeLabels
public import Flapjack.Compiler.Backend.BackendProps.StateCompiler
public import Flapjack.Compiler.Backend.BvlInline.SourceCompile

@[expose] public section

/-! backendProofScript.sml: incremental BVL/BVI inlining preserves entry names. -/
namespace Flapjack.Compiler.Backend.BvlInline
open Bvl

/-- HOL `inline_compile_inc_names` (`backendProofScript.sml:1752-1761`):
    incremental inlining preserves every program entry name. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "inline_compile_inc_names"]
theorem inlineCompileIncNames (l : Nat) (b : Bool) (i : Nat) (spt : Spt (Nat × Bvl.Exp))
    (prog : List (Nat × Nat × Bvl.Exp)) (inlines : Spt (Nat × Bvl.Exp))
    (prog3 : List (Nat × Nat × Bvl.Exp))
    (h : compileInc l b i spt prog = (inlines, prog3)) :
    prog3.map Prod.fst = prog.map Prod.fst := by
  have hp : prog3 = (compileInc l b i spt prog).2 := by
    rw [h]
  rw [hp]
  simp only [compileInc, tickCompileProg, List.map_map]
  have hopt : (Prod.fst ∘ optimise (α := Nat) b i) = Prod.fst := by
    funext e
    obtain ⟨name, arity, body⟩ := e
    rfl
  rw [hopt]
  exact mapFstTickInlineAll l spt prog

/-- HOL `bvi_inline_state_co_MAP_FST` (`backendProofScript.sml:1763-1771`):
    threading the BVI inliner through `state_co` preserves the entry names of
    the oracle's program component. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "bvi_inline_state_co_MAP_FST"]
theorem bviInline_stateCo_mapFst {α β : Type}
    (co : β → ((Spt (Nat × Bvi.Exp) × α) × List (Nat × Nat × Bvi.Exp))) (n : β) :
    (BackendProps.stateCo BviInline.compileIncSource co n).2.map Prod.fst =
      (co n).2.map Prod.fst := by
  simp only [BackendProps.stateCo]
  exact BviInline.Proofs.compileInc_mapFst _ _ _ _ rfl

end Flapjack.Compiler.Backend.BvlInline
