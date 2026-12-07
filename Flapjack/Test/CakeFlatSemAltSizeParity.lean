module

public import Flapjack.Compiler.Backend.Semantics.FlatSem.AltSize
public import Flapjack.Compiler.Backend.Semantics.FlatSem.Primitives

@[expose] public section

/-! Matched original HOL observations from `cake_flat_sem_alt_size_probe.out`. -/
namespace Flapjack.Test.CakeFlatSemAltSizeParity
open Flapjack.AstHOL Flapjack.Compiler.Backend.FlatSem
open Flapjack.Compiler.Backend.BackendCommon

/-- The flat-language expression type, kept short for the replay rows. -/
abbrev FlatExp := Flapjack.Compiler.Backend.FlatLang.Exp

example (e : FlatExp) : decAltSizeHOL e = 1 + expAltSizeHOL e := rfl

example (w : BitVec 64) : theLitvFloat64 (.litv (.float64 w)) = w := rfl

example (tr : Tra) (lit : Lit) :
    expAltSizeHOL (.lit tr lit) = 1 + (traSizeHOL tr + litSizeHOL lit) := rfl

example (tr : Tra) (ms : VarN) :
    expAltSizeHOL (.varLocal tr ms) = 1 + (traSizeHOL tr + mlstringSizeHOL ms) := rfl

example (tr : Tra) (args : List FlatExp) :
    expAltSizeHOL (.app tr (.src (.thunkOp .forceThunk)) args) =
      1 + (traSizeHOL tr +
        (Flapjack.Compiler.Backend.FlatLang.opSizeHOL (.src (.thunkOp .forceThunk)) +
          exp6AltSizeHOL args)) + 100 := rfl

example (tr : Tra) (args : List FlatExp) :
    expAltSizeHOL (.app tr (.id) args) =
      1 + (traSizeHOL tr +
        (Flapjack.Compiler.Backend.FlatLang.opSizeHOL (.id) + exp6AltSizeHOL args)) + 0 := rfl

example (x : FlatExp) : exp6AltSizeHOL [x] = 1 + (expAltSizeHOL x + 0) := rfl

example (x y : FlatExp) :
    exp6AltSizeHOL [x, y] = 2 + expAltSizeHOL x + expAltSizeHOL y := by
  simp [exp6AltSizeHOL]
  omega

example (body : FlatExp) : expAltSizeHOL body < exp3AltSizeHOL [(.pany, body)] := by
  simp [exp3AltSizeHOL, exp5AltSizeHOL]
  omega

example {C F : Type} (s : State C F) (v : Value) (body : FlatExp) :
    pmatchRows [(.pany, body)] s v = .match ([], .pany, body) := by
  simp [pmatchRows, pmatch]

end Flapjack.Test.CakeFlatSemAltSizeParity
