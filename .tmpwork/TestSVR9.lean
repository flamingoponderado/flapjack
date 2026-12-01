module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_block (maxApp : Nat) (x : ClosSem.Value) (p : List ClosSem.Value) (n : Nat) :
    ValueRel maxApp x (.block n p) ↔ ∃ xs, x = .block n xs ∧ List.Forall₂ (ValueRel maxApp) xs p := by
  aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)

theorem test_refptr (maxApp : Nat) (x : ClosSem.Value) (p : Nat) (b : Bool) :
    ValueRel maxApp x (.refPtr b p) ↔ x = .refPtr b p := by
  aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)

theorem test_closure (maxApp : Nat) (body : ClosLang.Exp) (arity : Nat)
    (env args : List ClosSem.Value) (loc : Option Nat) (x : ClosSem.Value)
    (h : ValueRel maxApp x (.closure loc args env arity body)) : ClosProps.isClos x := by
  cases h
  simp [ClosProps.isClos]

end Flapjack.Compiler.Backend.ClosNumber
