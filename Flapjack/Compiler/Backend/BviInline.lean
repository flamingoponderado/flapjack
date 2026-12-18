module

public import Flapjack.Compiler.Backend.Bvi.Syntax
public import Flapjack.Compiler.Backend.Bvi.Budget
public import Flapjack.Misc.Sptree
public import Flapjack.HolRef

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! BVI wrapper inlining and tick removal. -/
namespace Flapjack.Compiler.Backend.BviInline
open Bvi

/-- Repeat the BVI tick constructor. -/
@[hol "cakeml/compiler/backend/bvi_inlineScript.sml" "bvi_mk_tick_def"]
def mkTick : Nat → Exp → Exp
  | 0, e => e
  | n + 1, e => .tick (mkTick n e)

/-- Original `bvi_mk_tick_eq`: first-order form of the repeated tick, as used
    by the compute-friendly proof. -/
@[hol "cakeml/compiler/backend/bvi_inlineScript.sml" "bvi_mk_tick_eq"]
theorem mkTick_eq (n : Nat) (e : Exp) :
    mkTick n e = if n = 0 then e else .tick (mkTick (n - 1) e) := by
  cases n with
  | zero => simp [mkTick]
  | succ k => simp [mkTick]

/-- Check that expressions are exactly the variables named by the given
indices. This is executable infrastructure for the wrapper recognizer. -/
def matchesVariables : List Exp → List Nat → Bool
  | [], [] => true
  | .var index :: expressions, expected :: indices =>
      index == expected && matchesVariables expressions indices
  | _, _ => false

/-- Flapjack-specific correctness of the executable variable-list check:
it succeeds exactly on the corresponding list of variable expressions. -/
theorem matchesVariables_eq_true_iff (expressions : List Exp) (indices : List Nat) :
    matchesVariables expressions indices = true ↔ expressions = indices.map Exp.var := by
  induction indices generalizing expressions with
  | nil => cases expressions <;> simp [matchesVariables]
  | cons index rest ih =>
    cases expressions with
    | nil => simp [matchesVariables]
    | cons expression tail => cases expression <;> simp [matchesVariables, ih]

/-- Check the original worker-wrapper shape: the arguments are exactly the
worker's `arity` variables in order and the boxed values are exactly the
reversed `rets` variables, as in HOL's GENLIST equations. -/
@[hol "cakeml/compiler/backend/bvi_inlineScript.sml" "canonical_wrapper_def"]
def canonicalWrapper (name arity : Nat) : Exp → Bool
  | .letCall rets _ worker args (.op (.blockOp (.cons _)) values) =>
      worker != name && matchesVariables args (List.range arity) &&
        matchesVariables values (List.range rets).reverse
  | _ => false

/-- A wrapper is eligible exactly when it has the canonical worker shape. -/
@[hol "cakeml/compiler/backend/bvi_inlineScript.sml" "wrapper_ok_def"]
def wrapperOk (name arity : Nat) (body : Exp) : Bool :=
  canonicalWrapper name arity body

/-- The canonical worker-wrapper shape is accepted: the arguments are the
worker's three variables in order and the boxed values are the reversed
result variables. -/
@[hol "cakeml/compiler/backend/bvi_inlineScript.sml" "canonical_four_result_wrapper"]
theorem canonical_four_result_wrapper :
    wrapperOk 10 3
      (.letCall 4 0 11 [.var 0, .var 1, .var 2]
        (.op (.blockOp (.cons 7)) [.var 3, .var 2, .var 1, .var 0])) = true := by
  decide

/-- Every shape that deviates from the canonical wrapper is rejected. -/
@[hol "cakeml/compiler/backend/bvi_inlineScript.sml" "malformed_wrappers_rejected"]
theorem malformed_wrappers_rejected :
    wrapperOk 10 3
      (.letCall 4 0 10 [.var 0, .var 1, .var 2]
        (.op (.blockOp (.cons 7)) [.var 0, .var 1, .var 2, .var 3])) = false ∧
    wrapperOk 10 3
      (.letCall 4 0 11 [.var 0, .var 2, .var 1]
        (.op (.blockOp (.cons 7)) [.var 0, .var 1, .var 2, .var 3])) = false ∧
    wrapperOk 10 3
      (.letCall 4 0 11 [.var 0, .var 1, .var 2]
        (.op (.blockOp (.cons 7)) [.var 0, .var 1, .var 2])) = false ∧
    wrapperOk 10 3 (.return [.var 0, .var 1, .var 2]) = false := by
  decide

/-- Flapjack's bounded traversal of the BVI inliner. `Proofs.Total` proves a
sufficient bound; the total HOL definition remains to be ported and reviewed. -/
def inlineExpFuel : Nat → Spt (Nat × Exp) → Exp → Option Exp
  | 0, _, _ => none
  | fuel + 1, cache, e =>
      let visit := inlineExpFuel fuel cache
      match e with
      | .var n => some (.var n)
      | .ifThenElse x y z => do pure (.ifThenElse (← visit x) (← visit y) (← visit z))
      | .let xs y => do pure (.let (← xs.mapM visit) (← visit y))
      | .raise x => do pure (.raise (← visit x))
      | .tick x => do pure (.tick (← visit x))
      | .call ticks target xs handler => do
          let xs ← xs.mapM visit
          match handler with
          | some h => pure (.call ticks target xs (some (← visit h)))
          | none =>
              match target with
              | none => pure (.call ticks none xs none)
              | some name =>
                  match sptLookup name cache with
                  | some (arity, body) =>
                      if xs.length = arity then pure (.let xs (mkTick (ticks + 1) body))
                      else pure (.call ticks (some name) xs none)
                  | none => pure (.call ticks (some name) xs none)
      | .force loc n => some (.force loc n)
      | .op op xs => do pure (.op op (← xs.mapM visit))
      | .letCall rets ticks target xs y => do pure (.letCall rets ticks target (← xs.mapM visit) (← visit y))
      | .return xs => do pure (.return (← xs.mapM visit))

/-- Flapjack's bounded traversal of the source tick-removal pass. -/
def removeTicksFuel : Nat → Exp → Option Exp
  | 0, _ => none
  | fuel + 1, e =>
      let visit := removeTicksFuel fuel
      match e with
      | .var n => some (.var n)
      | .ifThenElse x y z => do pure (.ifThenElse (← visit x) (← visit y) (← visit z))
      | .let xs y => do pure (.let (← xs.mapM visit) (← visit y))
      | .raise x => do pure (.raise (← visit x))
      | .tick x => visit x
      | .call _ target xs handler => do
          pure (.call 0 target (← xs.mapM visit) (← handler.mapM visit))
      | .force loc n => some (.force loc n)
      | .op op xs => do pure (.op op (← xs.mapM visit))
      | .letCall rets _ target xs y => do pure (.letCall rets 0 target (← xs.mapM visit) (← visit y))
      | .return xs => do pure (.return (← xs.mapM visit))

/-- Retry an exhausted inlining traversal using a structural budget, retaining
every result obtained with the original fuel. -/
def inlineExpBounded (fuel : Nat) (cache : Spt (Nat × Exp)) (e : Exp) : Option Exp :=
  match inlineExpFuel fuel cache e with
  | some result => some result
  | none => inlineExpFuel (max fuel (expBudget e + 1)) cache e

/-- Retry tick removal using a structural budget only if the caller's fuel
was exhausted. -/
def removeTicksBounded (fuel : Nat) (e : Exp) : Option Exp :=
  match removeTicksFuel fuel e with
  | some result => some result
  | none => removeTicksFuel (max fuel (expBudget e + 1)) e

/-- Inline program entries in source order, threading the exact sparse cache. -/
def inlineAllFuel (fuel : Nat) : Spt (Nat × Exp) → List (Nat × Nat × Exp) →
    Option (Spt (Nat × Exp) × List (Nat × Nat × Exp))
  | cache, [] => some (cache, [])
  | cache, (name, arity, body) :: rest => do
      let body ← inlineExpBounded fuel cache body
      let cache := if wrapperOk name arity body then sptInsert name (arity, body) cache else cache
      let (cache, rest) ← inlineAllFuel fuel cache rest
      pure (cache, (name, arity, body) :: rest)

/-- Apply the inliner and tick-removal traversals to a whole program. The
retry wrappers have structurally sufficient bounds proved in `Proofs.Total`. -/
def compileProgFuel (fuel : Nat) (prog : List (Nat × Nat × Exp)) :
    Option (Spt (Nat × Exp) × List (Nat × Nat × Exp)) := do
  let (cache, prog) ← inlineAllFuel fuel .ln prog
  let prog ← prog.mapM fun (name, arity, body) => do
    pure (name, arity, ← removeTicksBounded fuel body)
  pure (cache, prog)

/-- Incremental wrapper inlining starts from the retained inline cache. -/
def compileIncFuel (fuel : Nat) (cache : Spt (Nat × Exp)) (prog : List (Nat × Nat × Exp)) :
    Option (Spt (Nat × Exp) × List (Nat × Nat × Exp)) := do
  let (cache, prog) ← inlineAllFuel fuel cache prog
  let prog ← prog.mapM fun (name, arity, body) => do
    pure (name, arity, ← removeTicksBounded fuel body)
  pure (cache, prog)

end Flapjack.Compiler.Backend.BviInline
