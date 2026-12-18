module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.FreeVars
public import Flapjack.Misc.List

@[expose] public section

/-! Free-variable membership across appended expression lists. -/
namespace Flapjack.Compiler.Backend.ClosProps

/-- A free variable occurs in an append exactly when it occurs in either list. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "fv_append"]
theorem freeVars_append (ys : List ClosLang.Exp) (v : Nat) (xs : List ClosLang.Exp) :
    freeVars v (xs ++ ys) ↔ freeVars v xs ∨ freeVars v ys := by
  induction xs with
  | nil => simp [freeVars]
  | cons x xs ih => simp [freeVars, ih, or_assoc]

/-- Original `fv_GENLIST_Var`: variable `v` is free in `GENLIST (Var tra) n`
exactly when `v < n`. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "fv_GENLIST_Var"]
theorem freeVars_genlist_var (v : Nat) (tra : BackendCommon.Tra) :
    ∀ n, freeVars v (genlist (fun i => ClosLang.Exp.var tra i) n) ↔ v < n := by
  intro n
  induction n with
  | zero => simp [genlist, freeVars]
  | succ n ih =>
    simp only [genlist, freeVars_append, ih, freeVars, freeVarExp, or_false]
    constructor
    · intro h
      omega
    · intro h
      omega

end Flapjack.Compiler.Backend.ClosProps
