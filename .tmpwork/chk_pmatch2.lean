import Flapjack.Compiler.Backend.StackRawCall
open Flapjack.Compiler.Backend.StackRawCall Flapjack.Compiler.Backend.StackLang

example {width : Nat} [NeZero width] (first second : HolProg width) :
    destCase first second = (match first with
      | .stackFree k => (match second with
        | .call none (.inl dest) none => some (k, dest)
        | _ => none)
      | _ => none) := by
  cases first
  all_goals cases second
  all_goals rfl
