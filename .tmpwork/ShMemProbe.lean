import Flapjack.Pancake.Semantics.PanItree.Theorems
import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

namespace Flapjack

example {width : Nat} {σ : Type} [NeZero width] (s : PanBStateFiniteExact width)
    (k : Nat) (ffi : HolFfiState σ) :
    (extHOL s k ffi).toExact.shMemaddrs = s.shMemaddrs := rfl

example {width : Nat} {σ : Type} [NeZero width] (s : PanBStateFiniteExact width)
    (k : Nat) (ffi : HolFfiState σ) :
    (extHOL s k ffi).toExact.memaddrs = s.memaddrs := rfl

example {width : Nat} {σ : Type} [NeZero width] (s : PanBStateFiniteExact width)
    (k : Nat) (ffi : HolFfiState σ) (h : (extHOL s k ffi).toExact.FiniteSupport) :
    PanSemStateFiniteExact.ofExact (extHOL s k ffi).toExact h = extHOL s k ffi := by
  simp only [PanSemStateFiniteExact.ofExact, extHOL]

end Flapjack
