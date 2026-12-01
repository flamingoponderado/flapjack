import Flapjack.Pancake.Semantics.PanItree.Theorems
import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

namespace Flapjack

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (fname : MlS) (args : List (ValueHOL width)) :
    PanSemStateFiniteExact.lookupCodeHOLFinite (extHOL s k ffi).code.lookup fname args =
      PanSemStateFiniteExact.lookupCodeCanonicalHOL s.code fname args := by
  rw [show (extHOL s k ffi).code = s.code from rfl]
  rfl

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (kind : VarKind) (name : MlS)
    (v : ValueHOL width) :
    isValidValueHOLExact (extHOL s 0 (Classical.choice (Classical.decEq (HolFfiState σ)))).toExact
      kind name v = isValidValueBState s kind name v := by
  sorry

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (kind : VarKind) (name : MlS)
    (v : ValueHOL width) (k : Nat) (ffi : HolFfiState σ) :
    isValidValueHOLExact (extHOL s k ffi).toExact kind name v = isValidValueBState s kind name v := by
  rfl

end Flapjack
