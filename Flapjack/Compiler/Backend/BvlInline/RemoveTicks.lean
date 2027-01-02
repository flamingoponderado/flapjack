module

public import Flapjack.Misc.Option.MapM
public import Flapjack.Compiler.Backend.BvlInline.Proofs.TraversalTotal
public import Flapjack.Compiler.Backend.Semantics.BvlSem.Measure
public import Flapjack.Misc.ListEl
public import Flapjack.HolRef
public import Aesop

@[expose] public section

/-! Total source-shaped BVL tick removal and its executable correspondence. -/
namespace Flapjack.Compiler.Backend.BvlInline
open BvlSem

mutual
/-- Remove tick accounting from one expression. -/
@[hol "cakeml/compiler/backend/bvl_inlineScript.sml" "remove_ticks_sing_def"]
def removeTicksSing : Bvl.Exp → Bvl.Exp
  | .var n => .var n
  | .ifThenElse a b c => .ifThenElse (removeTicksSing a) (removeTicksSing b) (removeTicksSing c)
  | .let xs body => .let (removeTicksList xs) (removeTicksSing body)
  | .raise body => .raise (removeTicksSing body)
  | .handle body handler => .handle (removeTicksSing body) (removeTicksSing handler)
  | .tick body => removeTicksSing body
  | .force location index => .force location index
  | .op op xs => .op op (removeTicksList xs)
  | .call _ dest xs => .call 0 dest (removeTicksList xs)
termination_by expression => sizeOf expression

/-- Remove tick accounting from a list of expressions. -/
@[hol "cakeml/compiler/backend/bvl_inlineScript.sml" "remove_ticks_sing_def"]
def removeTicksList : List Bvl.Exp → List Bvl.Exp
  | [] => []
  | e :: es => removeTicksSing e :: removeTicksList es
termination_by expressions => sizeOf expressions
end

/-- List form of tick removal; the mutual traversal satisfies the original
list and singleton equations and has the same result for every input. -/
@[hol "cakeml/compiler/backend/bvl_inlineScript.sml" "remove_ticks_def"]
def removeTicks (expressions : List Bvl.Exp) : List Bvl.Exp := removeTicksList expressions

/-- Original cons equation for tick removal, with HOL's `HD` as `holHd`.
Length note: HOL 4 lines; Lean 3 lines (about 0.8x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "remove_ticks_CONS"]
theorem remove_ticks_CONS (xs : List Bvl.Exp) (x : Bvl.Exp) :
    removeTicks (x :: xs) = @holHd Bvl.Exp ⟨.var 0⟩ (removeTicks [x]) :: removeTicks xs := by
  simp [removeTicks, removeTicksList, holHd]

/-- Removing ticks from a tick-wrapped expression leaves the same list.
Length note: HOL 4 lines; Lean 6 lines (about 1.5x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "remove_ticks_mk_tick"]
theorem remove_ticks_mk_tick (n : Nat) (r : Bvl.Exp) :
    removeTicks [Bvl.mkTick n r] = removeTicks [r] := by
  induction n with
  | zero => simp [Bvl.mkTick]
  | succ n ih =>
    simpa [Bvl.mkTick, removeTicks, removeTicksList, removeTicksSing] using ih

/-- The single-expression and list traversals agree with tick removal. -/
@[hol "cakeml/compiler/backend/bvl_inlineScript.sml" "remove_ticks_sing"]
theorem removeTicksSing_equivalence :
    (∀ expression, removeTicks [expression] = [removeTicksSing expression]) ∧
      (∀ expressions, removeTicksList expressions = removeTicks expressions) := by
  constructor
  · intro expression; simp [removeTicks, removeTicksList]
  · intro expressions; rfl

/-- The list traversal is the map of the corresponding single-expression traversal. -/
theorem removeTicksList_eq_map (expressions : List Bvl.Exp) :
    removeTicksList expressions = expressions.map removeTicksSing := by
  induction expressions with
  | nil => simp [removeTicksList]
  | cons first rest ih => simp [removeTicksList, ih]

/-- Any successful fuel-bounded run agrees with the total source traversal. -/
theorem removeTicksFuel_eq (fuel : Nat) (expression result : Bvl.Exp)
    (run : removeTicksFuel fuel expression = some result) : result = removeTicksSing expression := by
  induction fuel generalizing expression result with
  | zero => simp [removeTicksFuel] at run
  | succ fuel ih =>
    cases expression <;> simp only [removeTicksFuel] at run <;>
      simp only [removeTicksSing]
    all_goals try (simp only [bind, Option.bind] at run)
    all_goals repeat' split at run
    all_goals try simp_all [removeTicksList_eq_map]
    all_goals aesop (add safe apply mapM_eq_map)

/-- The production bounded traversal always returns the total source result. -/
theorem removeTicksBounded_eq (fuel : Nat) (expression : Bvl.Exp) :
    removeTicksBounded fuel expression = some (removeTicksSing expression) := by
  cases first : removeTicksFuel fuel expression with
  | some result =>
    have correct := removeTicksFuel_eq fuel expression result first
    simp [removeTicksBounded, first, correct]
  | none =>
    have bound : BvlToBvi.expBudget expression < max fuel (BvlToBvi.expBudget expression + 1) := by omega
    obtain ⟨result, run⟩ := removeTicksFuel_succeeds _ expression bound
    have correct := removeTicksFuel_eq _ expression result run
    simp [removeTicksBounded, first, run, correct]

/-- Tick removal preserves the number of expressions. -/
@[hol "cakeml/compiler/backend/bvl_inlineScript.sml" "LENGTH_remove_ticks"]
theorem LENGTH_remove_ticks (xs : List Bvl.Exp) :
    (removeTicks xs).length = xs.length := by
  induction xs with
  | nil => simp [removeTicks, removeTicksList]
  | cons x rest ih =>
    have ih' : (removeTicksList rest).length = rest.length := by
      simpa [removeTicks] using ih
    simp only [removeTicks, removeTicksList, List.length_cons, ih']

/-- The tick-free singleton is exactly a singleton list. -/
@[hol "cakeml/compiler/backend/bvl_inlineScript.sml" "remove_ticks_SING"]
theorem remove_ticks_SING (r : Bvl.Exp) :
    [@holHd Bvl.Exp ⟨.var 0⟩ (removeTicks [r])] = removeTicks [r] := by
  simp [removeTicks, removeTicksList, holHd]

end Flapjack.Compiler.Backend.BvlInline
