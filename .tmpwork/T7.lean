import Flapjack.Pancake.Semantics.PanItree.BState
open Flapjack
namespace Flapjack
def testA {w : Nat} [NeZero w] (s : PanBStateFiniteExact w) (m : RiscV.Word w → HolWordLab w) :
    PanBStateFiniteExact w :=
  { s with memory := m }
def testB {w : Nat} [NeZero w] (s : PanBStateFiniteExact w) (f : RiscV.Word w → RiscV.Word w → HolWordLab w)
    (a b : RiscV.Word w) : PanBStateFiniteExact w :=
  { s with memory := f a b }
end Flapjack
