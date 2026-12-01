import Flapjack.Compiler.Backend.Semantics.ClosSem.Measure
open Flapjack.Compiler.Backend.ClosSem
open Flapjack.Compiler.Backend.BackendCommon
open Flapjack.Compiler.Backend.ClosLang
open Flapjack.SemanticPrimitivesHOL
set_option pp.universes false
#check @expWeight.eq_def
example (sclock s' : Nat) (h : s' ≤ sclock) (trace : Tra) (args : List Exp)
    (hop : ClosLang.Op.thunkOp AstHOL.ThunkOp.forceThunk = ClosLang.Op.thunkOp AstHOL.ThunkOp.forceThunk) :
    s' < sclock ∨ s' = sclock ∧ 5 < 1 + expWeight (.op trace (.thunkOp .forceThunk) args) := by
  simp_all [expsWeight, expWeight, appUnit]
  omega
