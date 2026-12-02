module

public import Flapjack.Compiler.Backend.ClosLang.Syntax
public import Flapjack.Misc.Sptree

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosKnown

/-- Complete original value approximation, retaining the actual closure body
and recursive tuple payload rather than an arbitrary syntax parameter. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "val_approx"]
inductive ValApprox where
  | closNoInline : Nat → Nat → ValApprox
  | clos : Nat → Nat → ClosLang.Exp → Nat → ValApprox
  | tuple : Nat → List ValApprox → ValApprox
  | int : Int → ValApprox
  | other
  | impossible

/-- The original three alternatives include a complete expression for let-inlining. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "inliningDecision"]
inductive InliningDecision where
  | nothing
  | annotate : Nat → InliningDecision
  | letInline : ClosLang.Exp → InliningDecision

/-- Complete original `globalOpt` datatype: the approximation of a global
operation, carrying the integer or tuple tag or nothing. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "globalOpt"]
inductive GlobalOpt where
  | gOInt : Int → GlobalOpt
  | gONullTuple : Nat → GlobalOpt
  | gONone : GlobalOpt

/-- Original `isGlobal_def`: true exactly for `GlobOp (Global _)`, false for
any other operation. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "isGlobal_def"]
def isGlobal : ClosLang.Op → Bool
  | .globOp (.global _) => true
  | _ => false

/-- Original `isGlobal_pmatch`: the same truth table written as a pattern match.
In Lean the match is definitionally `isGlobal`, so this is `rfl`. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "isGlobal_pmatch"]
theorem isGlobal_pmatch (op : ClosLang.Op) :
    isGlobal op = (match op with
      | .globOp (.global _) => true
      | _ => false) := rfl

/-- Original `gO_destApx_def`: an integer approximation is a `gO_Int`, an empty
tuple is a `gO_NullTuple` at its tag, and everything else is `gO_None`. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "gO_destApx_def"]
def gODestApx : ValApprox → GlobalOpt
  | .int i => .gOInt i
  | .tuple tag args => if args.isEmpty then .gONullTuple tag else .gONone
  | _ => .gONone

/-- Complete four-field configuration, with the literal spt approximation tree. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "config"]
structure Config where
  inlineMaxBodySize : Nat
  inlineFactor : Nat
  initialInlineFactor : Nat
  valApproxSpt : Spt ValApprox

@[hol "cakeml/compiler/backend/clos_knownScript.sml" "default_inline_factor_def"]
def defaultInlineFactor : Nat := 8

@[hol "cakeml/compiler/backend/clos_knownScript.sml" "default_max_body_size_def"]
def defaultMaxBodySize (maxApp inlineFactor : Nat) : Nat :=
  (maxApp + 1) * inlineFactor

@[hol "cakeml/compiler/backend/clos_knownScript.sml" "mk_config_def"]
def mkConfig (maxBodySize inlineFactor : Nat) : Config :=
  ⟨maxBodySize, inlineFactor, inlineFactor, .ln⟩

@[hol "cakeml/compiler/backend/clos_knownScript.sml" "default_config_def"]
def defaultConfig (maxApp : Nat) : Config :=
  mkConfig (defaultMaxBodySize maxApp defaultInlineFactor) defaultInlineFactor

@[hol "cakeml/compiler/backend/clos_knownScript.sml" "dec_inline_factor_def"]
def decInlineFactor (c : Config) : Config :=
  { c with inlineFactor := c.inlineFactor / 2 }

@[hol "cakeml/compiler/backend/clos_knownScript.sml" "reset_inline_factor_def"]
def resetInlineFactor (c : Config) : Config :=
  { c with inlineFactor := c.initialInlineFactor }

/-- Read the retained value approximations, or the empty tree if the pass is
disabled. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "option_val_approx_spt_def"]
def optionValApproxSpt : Option Config → Spt ValApprox
  | none => .ln
  | some config => config.valApproxSpt

/-- Replace retained value approximations without enabling a disabled pass. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "option_upd_val_spt_def"]
def optionUpdValSpt (approximations : Spt ValApprox) : Option Config → Option Config
  | none => none
  | some config => some { config with valApproxSpt := approximations }

end Flapjack.Compiler.Backend.ClosKnown
