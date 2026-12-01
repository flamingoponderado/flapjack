import Flapjack.Compiler.Backend.Semantics.ClosSem.Measure
open Flapjack.Compiler.Backend.ClosSem
open Flapjack.Compiler.Backend.BackendCommon
open Flapjack.Compiler.Backend.ClosLang
open Flapjack.SemanticPrimitivesHOL

example (sclock s' : Nat) (h : s' ≤ sclock) (trace : Tra) (args : List Exp) :
    s' < sclock ∨ s' = sclock ∧ 5 < 1 + expWeight (.op trace (.thunkOp .forceThunk) args) := by
  simp only [expWeight]
  omega

example (sclock s' : Nat) (h : s' ≤ sclock) (trace : Tra) (args : List Exp) :
    s' < sclock ∨ s' = sclock ∧ 5 < 1 + expWeight (.op trace (.thunkOp .forceThunk) args) := by
  simp only [Prod.lex_def]
  simp only [expsWeight, expWeight]
  omega
