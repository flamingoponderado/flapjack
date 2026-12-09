module

public import Flapjack.Compiler.Backend.BvlInline.SourceCompile

@[expose] public section

/-! backendProofScript.sml: incremental BVL inlining preserves entry names. -/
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

end Flapjack.Compiler.Backend.BvlInline
