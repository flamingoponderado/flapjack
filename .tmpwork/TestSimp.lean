import Flapjack.Pancake.Semantics.LoopSemStateExact.Evaluate

open Flapjack
open Flapjack.LoopSemStateFiniteExact

example {width : Nat} [NeZero width] :
    (∀ n : Nat, (some (LoopResultExact.error : LoopResultExact width)) ≠ some (.break n)) := by
  simp

example {width : Nat} [NeZero width] :
    ((∀ n : Nat, (some (LoopResultExact.error : LoopResultExact width)) ≠ some (.break n)) ∧
      (∀ n : Nat, (some (LoopResultExact.error : LoopResultExact width)) ≠ some (.continue n))) := by
  simp
