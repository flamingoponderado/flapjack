module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.EvaluateShape
public import Flapjack.SemanticPrimitivesProps.ResultRelation

@[expose] public section

/-! The generic closure-to-closure evaluation simulation of the props theory.

HOL's `eval_sim` (`closPropsScript.sml:2788`) relates two closure
configurations and takes an `allow_fail` flag, unlike the closure-to-BVL
`evalSim` of `ClosToBvl/Proofs/EvalSim.lean`, which relates a closure
configuration to a BVL one and takes a start label. -/
namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack Flapjack.SemanticPrimitivesHOL Flapjack.SemanticPrimitivesProps
open Flapjack.Compiler.Backend.ClosSem

/-- Original `eval_sim_def`: every terminating source evaluation that matches the
    relation is matched by a target evaluation with related results and the same
    FFI state, possibly with extra clock. `allowFail` disables the type-error
    exclusion on the source result. -/
def evalSimProps {C₁ C₂ F : Type} (ffi : HolFfiState F) (maxApp : Nat)
    (code1 : HolFiniteMapExact Nat (Nat × ClosLang.Exp)) (co1 : CompileOracle C₁)
    (cc1 : Compiler C₁) (es1 : List ClosLang.Exp)
    (code2 : HolFiniteMapExact Nat (Nat × ClosLang.Exp)) (co2 : CompileOracle C₂)
    (cc2 : Compiler C₂) (es2 : List ClosLang.Exp)
    (rel : HolFiniteMapExact Nat (Nat × ClosLang.Exp) → CompileOracle C₁ → Compiler C₁ →
      List ClosLang.Exp → HolFiniteMapExact Nat (Nat × ClosLang.Exp) → CompileOracle C₂ →
      Compiler C₂ → List ClosLang.Exp → Prop)
    (allowFail : Bool) : Prop :=
  ∀ (k : Nat) (res1 : Result (List ClosSem.Value) ClosSem.Value) (s2 : State C₁ F),
    evaluate es1 [] (initialState ffi maxApp code1 co1 cc1 k) = (res1, s2) ∧
    (allowFail = true ∨ res1 ≠ .err (.abort .typeError)) ∧
    rel code1 co1 cc1 es1 code2 co2 cc2 es2 →
    ∃ (ck : Nat) (res2 : Result (List ClosSem.Value) ClosSem.Value) (t2 : State C₂ F),
      evaluate es2 [] (initialState ffi maxApp code2 co2 cc2 (k + ck)) = (res2, t2) ∧
      resultRel (fun _ _ => True) (fun _ _ => True) res1 res2 ∧ s2.ffi = t2.ffi

end Flapjack.Compiler.Backend.ClosProps
