module

public import Flapjack.Compiler.Backend.BvlInline.Program
public import Flapjack.Compiler.Backend.BvlInline.Proofs.RecursionProduction

@[expose] public section

/-! The production and original-shaped BVL program inliners agree. -/
namespace Flapjack.Compiler.Backend.BvlInline
open Bvl

/-- Accumulating a prefix is equivalent to prepending it after a run.
Length note: HOL 9 lines; Lean 13 lines (about 1.4x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "tick_inline_all_acc"]
theorem tickInlineAll_acc (limit : Nat) (cache : Spt (Nat × Exp))
    (program : List (Nat × Nat × Exp)) (acc : List (Nat × Nat × Exp)) :
    tickInlineAll limit cache program acc =
      let result := tickInlineAll limit cache program []
      (result.1, acc.reverse ++ result.2) := by
  induction program generalizing cache acc with
  | nil => simp [tickInlineAll]
  | cons entry rest ih =>
    obtain ⟨name, arity, body⟩ := entry
    simp only [tickInlineAll]
    rw [ih _ ((name, arity, tickInlineSing cache body) :: acc),
      ih _ [(name, arity, tickInlineSing cache body)]]
    simp [List.reverse_cons, List.append_assoc]

/-- For every program and fuel, the executed inliner produces the same
cache and program as the total source traversal. This executable
correspondence has no standalone HOL declaration. -/
theorem tickInlineAllFuel_eq (fuel limit : Nat) (cache : Spt (Nat × Exp))
    (program : List (Nat × Nat × Exp)) :
    tickInlineAllFuel fuel limit cache program = some (tickCompileProg limit cache program) := by
  induction program generalizing cache with
  | nil => simp [tickInlineAllFuel, tickCompileProg, tickInlineAll]
  | cons entry rest ih =>
    obtain ⟨name, arity, body⟩ := entry
    simp only [tickInlineAllFuel, inlineExpBounded_eq]
    simp only [bind, Option.bind]
    rw [tickCompileProg, tickInlineAll, tickInlineAll_acc]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    simp [smallExpBounded_eq, recursiveBounded_eq, mustInline, isSmall, isRec, isRecList, ih]
    by_cases zero : isSmallSing limit (tickInlineSing cache body) = 0 <;>
      simp [zero, tickCompileProg]

/-- Inlining preserves program entry names and accumulator order. -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "tick_inline_all_names"]
theorem tickInlineAllNames {A : Type} (limit : Nat) (cache : Spt (Nat × Exp))
    (program : List (Nat × Nat × Exp)) (_unused : A) (finalCache : Spt (Nat × Exp))
    (output acc : List (Nat × Nat × Exp))
    (run : tickInlineAll limit cache program acc = (finalCache, output)) :
    acc.reverse.map Prod.fst ++ program.map Prod.fst = output.map Prod.fst := by
  induction program generalizing cache acc with
  | nil =>
    simp [tickInlineAll] at run
    rcases run with ⟨_, rfl⟩
    simp
  | cons entry rest ih =>
    obtain ⟨name, arity, body⟩ := entry
    simp only [tickInlineAll] at run
    have result := ih _ _ run
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using result

/-- Program inlining preserves the complete list of entry names. -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "MAP_FST_tick_inline_all"]
theorem mapFstTickInlineAll (limit : Nat) (cache : Spt (Nat × Exp))
    (program : List (Nat × Nat × Exp)) :
    (tickInlineAll limit cache program []).2.map Prod.fst = program.map Prod.fst := by
  cases run : tickInlineAll limit cache program [] with
  | mk finalCache output =>
    have names := tickInlineAllNames limit cache program () finalCache output [] run
    simpa [run] using names.symm

/-- A nonempty program compiles to a nonempty output with the same head label
and the tail labels unchanged.
Length note: HOL 7 lines; Lean 17 lines (about 2.4x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "tick_compile_prog_IMP"]
theorem tick_compile_prog_IMP (limit : Nat) (q0 : Spt (Nat × Exp))
    (k : Nat) (prog : Nat × Exp) (t : List (Nat × Nat × Exp))
    (cs1 : Spt (Nat × Exp)) (prog1 : List (Nat × Nat × Exp))
    (run : tickCompileProg limit q0 ((k, prog) :: t) = (cs1, prog1)) :
    ∃ p1 : Nat × Exp, ∃ vs : List (Nat × Nat × Exp),
      prog1 = (k, p1) :: vs ∧ vs.map Prod.fst = t.map Prod.fst := by
  have names := tickInlineAllNames limit q0 ((k, prog) :: t) () cs1 prog1 [] (by
    simpa [tickCompileProg] using run)
  have names' : k :: t.map Prod.fst = prog1.map Prod.fst := by
    simpa using names
  cases prog1 with
  | nil => simp at names'
  | cons head rest =>
    obtain ⟨first, p1⟩ := head
    simp only [List.map_cons, List.cons.injEq] at names'
    obtain ⟨rfl, tailEq⟩ := names'
    exact ⟨p1, rest, rfl, tailEq.symm⟩

end Flapjack.Compiler.Backend.BvlInline
