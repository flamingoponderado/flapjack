import Flapjack.Compiler.Backend.StackRawCall
open Flapjack.Compiler.Backend.StackRawCall Flapjack.Compiler.Backend.StackLang

example {width : Nat} [NeZero width] (first second : HolProg width) :
    destCase first second = (match first with
      | .stackFree k => (match second with
        | .call none (.inl dest) none => some (k, dest)
        | _ => none)
      | _ => none) := by
  cases first with
  | stackFree k =>
    cases second with
    | call handler target tail =>
      cases handler
      all_goals cases target
      all_goals cases tail
      all_goals rfl
    | _ => rfl
  | _ => rfl
