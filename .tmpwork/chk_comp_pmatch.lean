import Flapjack.Compiler.Backend.StackRawCall
open Flapjack Flapjack.Compiler.Backend.StackRawCall Flapjack.Compiler.Backend.StackLang

example {width : Nat} [NeZero width] (i : Spt Nat) (p : HolProg width) :
    compTop i p = (match p with
      | .seq p1 p2 => .seq (comp i p1) (comp i p2)
      | _ => comp i p) := by
  rfl

example {width : Nat} [NeZero width] (i : Spt Nat) (p : HolProg width) :
    comp i p = (match p with
      | .seq p1 p2 => compSeq p1 p2 i (.seq (comp i p1) (comp i p2))
      | .ite c r ri p1 p2 => .ite c r ri (comp i p1) (comp i p2)
      | .loop body => .loop (comp i body)
      | .call (some (body, lr, l1, l2)) dest none =>
          .call (some (comp i body, lr, l1, l2)) dest none
      | .call (some (body, lr, l1, l2)) dest (some (handler, k1, k2)) =>
          .call (some (comp i body, lr, l1, l2)) dest (some (comp i handler, k1, k2))
      | other => other) := by
  rfl
