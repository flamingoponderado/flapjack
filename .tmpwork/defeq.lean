module

public import Flapjack.Pancake.Semantics.PanItree.Theorems

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) : (bstHOL s).memaddrs = s.memaddrs := rfl

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    DecidablePred (bstHOL s).memaddrs = DecidablePred s.memaddrs := rfl

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) [h : DecidablePred s.memaddrs] :
    (h : DecidablePred (bstHOL s).memaddrs) = h := rfl

end Flapjack
