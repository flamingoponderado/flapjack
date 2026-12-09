module

public import Flapjack.Compiler.Backend.StackToLab.Compile
public import Flapjack.Compiler.Backend.BackendProps.Pure

@[expose] public section

/-! `compile_no_stubs_wrap_pure_co` (`backendProofScript.sml:822`): wrapping
`stack_to_lab$compile_no_stubs` around an oracle is the same as composing the
reviewed `pure_co` with that oracle. -/

namespace Flapjack.Compiler.Backend.BackendProof

open Flapjack

/-- Exact HOL `compile_no_stubs_wrap_pure_co` (`backendProofScript.sml:822`):
    the wrapped oracle equals `pure_co` applied to `compile_no_stubs`, composed
    with the original oracle.  HOL's oracle entry is the right-associated triple
    `β # (num # γ prog) list # δ`; its third component `b` is bound but never
    used, so Lean names it `_`.  `γ` is HOL's type-indexed word dimension,
    rendered as `width` with `[NeZero width]`; `γ prog` is
    `StackLang.HolProg width` and `γ sec list` the result of the reviewed
    `compile_no_stubs`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "compile_no_stubs_wrap_pure_co"
  (words_as_type_indexed_bitvec)]
theorem compileNoStubs_wrapPureCo {α β δ : Type} {width : Nat} [NeZero width]
    (coracle : α → β × (List (Nat × StackLang.HolProg width) × δ))
    (rn : Spt Nat) (j : Bool) (offs : BitVec width × BitVec width) (sp : Nat) :
    (fun n => let ⟨c, p, _⟩ := coracle n
      (c, StackToLab.compileNoStubs rn j offs sp p)) =
    BackendProps.pureCo (fun x => StackToLab.compileNoStubs rn j offs sp x.1) ∘ coracle := by
  funext n
  simp only [Function.comp_apply, BackendProps.pureCo]

end Flapjack.Compiler.Backend.BackendProof
