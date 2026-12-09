module

public import Flapjack.Compiler.Backend.ClosKnown.Compile

@[expose] public section

/-! The complete known-function pass preserves the static configuration. -/
namespace Flapjack.Compiler.Backend.ClosKnown
open ClosLang

/-- Original `known_compile_static_conf` (`backendProofScript.sml:376`): the
complete known-function compiler leaves `known_static_conf` unchanged. The only
configuration component it rewrites is `val_approx_spt`, which
`reset_inline_factor` does not read. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "known_compile_static_conf" 376]
theorem knownCompile_staticConf (config : Option Config) (input : List Exp)
    (next : Option Config) (output : List Exp)
    (run : compile config input = (next, output)) :
    knownStaticConf next = knownStaticConf config := by
  cases config with
  | none =>
    simp [compile] at run
    obtain ⟨rfl, _⟩ := run
    rfl
  | some c =>
    cases h : knownListTotal c (ClosFvs.compile input) [] .ln with
    | mk result globals =>
      simp only [compile, h, Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      simp only [knownStaticConf, resetInlineFactor]

/-- Original `known_option_upd_val_spt_eq` (`backendProofScript.sml:385`):
replacing the retained value approximations leaves the pass enabled and the
static configuration unchanged. HOL cases on the option and unfolds the three
definitions. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "known_option_upd_val_spt_eq" 385]
theorem knownOptionUpdValSpt_eq (spt : Spt ValApprox) (kc : Option Config) :
    Option.isSome (optionUpdValSpt spt kc) = Option.isSome kc ∧
      knownStaticConf (optionUpdValSpt spt kc) = knownStaticConf kc := by
  cases kc with
  | none => simp [optionUpdValSpt]
  | some c => simp [optionUpdValSpt, knownStaticConf, resetInlineFactor]

end Flapjack.Compiler.Backend.ClosKnown
