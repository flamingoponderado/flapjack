import Flapjack.Compiler.Backend.Semantics.ClosSem.Measure
open Flapjack.Compiler.Backend.ClosSem
open Flapjack.Compiler.Backend.BackendCommon
open Flapjack.Compiler.Backend.ClosLang
open Flapjack.SemanticPrimitivesHOL

example (trace : Tra) (args : List Exp) :
    expWeight (.op trace (.thunkOp .forceThunk) args) = 101 + expsWeight args := by
  simp only [expWeight]

example : expsWeight [appUnit (.var .none 0)] = 5 := by
  simp only [expsWeight, expWeight, appUnit]

example (trace : Tra) (args : List Exp) :
    expsWeight [appUnit (.var .none 0)] <
      expsWeight [.op trace (.thunkOp .forceThunk) args] := by
  simp only [expsWeight, expWeight, appUnit]
  omega
