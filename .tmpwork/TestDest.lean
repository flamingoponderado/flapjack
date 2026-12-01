module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.DestClosure

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosProps
open ClosSem

theorem test_none_append2 {α : Type} (maxApp : Nat) (_l : α) (f : Value)
    (args1 args2 : List Value)
    (h : args1.length + args2.length ≤ maxApp ∧
      destClosure maxApp none f (args1 ++ args2) = none) :
    destClosure maxApp none f args2 = none := by
  obtain ⟨bound, run⟩ := h
  cases f with
  | closure location supplied env arity body =>
    have hcheck : checkLoc maxApp none location arity (args1 ++ args2).length supplied.length = true := by
      simp only [checkLoc, decide_eq_true_eq, List.length_append]
      omega
    have hsmall : decide (supplied.length < arity) = false := by
      simp only [destClosure, hcheck, Bool.true_and] at run
      split at run
      · simp at run
      · assumption
    simp [destClosure, hsmall]
  | recclosure location supplied env functions index =>
    cases hfound : functions[index]? with
    | none =>
      simp only [destClosure, hfound]
    | some entry =>
      obtain ⟨arity, body⟩ := entry
      simp only [destClosure, hfound] at run ⊢
      have hcheck : checkLoc maxApp none (location.map (fun loc => 2 * index + loc)) arity
          (args1 ++ args2).length supplied.length = true := by
        simp only [checkLoc, decide_eq_true_eq, List.length_append]
        omega
      have hsmall : decide (supplied.length < arity) = false := by
        simp only [hcheck, Bool.true_and] at run
        split at run
        · simp at run
        · assumption
      simp [hsmall]
  | _ =>
    simp only [destClosure] at run ⊢

end Flapjack.Compiler.Backend.ClosProps
