module

public import Flapjack.Compiler.Backend.ClosMti.Proofs.TotalView
public import Flapjack.Compiler.Backend.ClosMti.Proofs.Sizes
public import Flapjack.Compiler.Backend.ClosMti.Proofs.Budget

@[expose] public section

/-! Idempotence of argument and application collection under the total
multi-argument traversal. -/
namespace Flapjack.Compiler.Backend.ClosMti
open ClosLang

/-- Flapjack infrastructure: `collectArgs` returns its argument unchanged
unless it is an unannotated function with no free-variable list. -/
theorem collectArgs_introExp_of_notFnNone (maxApp numArgs : Nat) (e : Exp)
    (h : ∀ (name : Flapjack.Basis.Pure.MlString.MlString) (arity : Nat) (body : Exp),
      e ≠ .fn name none none arity body) :
    collectArgs maxApp numArgs (introExp maxApp e) = (numArgs, introExp maxApp e) := by
  cases e with
  | var t n =>
      rw [introExp_var]
      simp [collectArgs]
  | ifThenElse t x y z =>
      rw [introExp_if]
      simp [collectArgs]
  | «let» t xs body =>
      rw [introExp_let]
      simp [collectArgs]
  | raise t body =>
      rw [introExp_raise]
      simp [collectArgs]
  | handle t body handler =>
      rw [introExp_handle]
      simp [collectArgs]
  | tick t body =>
      rw [introExp_tick]
      simp [collectArgs]
  | call t ticks location args =>
      rw [introExp_call]
      simp [collectArgs]
  | app t loc body args =>
      cases loc with
      | none =>
          rw [introExp_app_none]
          simp [collectArgs]
      | some l =>
          rw [introExp_app_some]
          simp [collectArgs]
  | fn name loc fvs arity body =>
      cases loc with
      | some l =>
          rw [introExp_fn_location]
          simp [collectArgs]
      | none =>
          cases fvs with
          | some v =>
              rw [introExp_fn_vars]
              simp [collectArgs]
          | none => exact absurd rfl (h name arity body)
  | letrec names loc fvs funs body =>
      cases loc with
      | some l =>
          rw [introExp_letrec_location]
          simp [collectArgs]
      | none =>
          cases fvs with
          | some v =>
              rw [introExp_letrec_vars]
              simp [collectArgs]
          | none =>
              rw [introExp_letrec_none]
              simp [collectArgs]
  | op t operator args =>
      rw [introExp_op]
      simp [collectArgs]

/-- HOL `collect_args_idem` (`clos_mtiScript.sml:183`): collecting arguments
    from the transformed result leaves the collected pair unchanged. The
    source's `HD (intro_multi max_app [e'])` is the single transformed
    expression, which the total view writes as `introExp maxApp e'`. -/
@[hol "cakeml/compiler/backend/clos_mtiScript.sml" "collect_args_idem"]
theorem collectArgs_idem (maxApp numArgs : Nat) (e : Exp) (numArgs' : Nat) (e' : Exp)
    (h : collectArgs maxApp numArgs e = (numArgs', e')) :
    collectArgs maxApp numArgs' (introExp maxApp e') = (numArgs', introExp maxApp e') := by
  revert numArgs e numArgs' e' h
  refine collectArgs.induct maxApp (fun numArgs e => ∀ numArgs' e',
    collectArgs maxApp numArgs e = (numArgs', e') →
      collectArgs maxApp numArgs' (introExp maxApp e') =
        (numArgs', introExp maxApp e')) ?_ ?_ ?_
  · intro numArgs t more body cond ih numArgs' e' run
    simp only [collectArgs, cond, ite_true] at run
    exact ih numArgs' e' run
  · intro numArgs t more body cond numArgs' e' run
    simp only [collectArgs, cond, ite_false, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    cases hca : collectArgs maxApp more body with
    | mk a' b' =>
      have moreLe := collect_args_more maxApp more body a' b' hca.symm
      rw [introExp_fn_none]
      simp only [hca]
      have big : ¬ (numArgs + a' ≤ maxApp) := by omega
      simp only [collectArgs, big, ite_false]
  · intro numArgs e other numArgs' e' run
    simp only [collectArgs] at run
    obtain ⟨rfl, rfl⟩ := run
    exact collectArgs_introExp_of_notFnNone maxApp numArgs e other

/-- Flapjack infrastructure: `collectApps` returns its argument unchanged
unless it is an unannotated application with no collected arguments. -/
theorem collectApps_introExp_of_notAppNone (maxApp : Nat) (args : List Exp) (e : Exp)
    (h : ∀ (t : BackendCommon.Tra) (body : Exp) (more : List Exp),
      e ≠ .app t none body more) :
    collectApps maxApp (introList maxApp args) (introExp maxApp e) =
      (introList maxApp args, introExp maxApp e) := by
  cases e with
  | var t n =>
      rw [introExp_var]
      simp [collectApps]
  | ifThenElse t x y z =>
      rw [introExp_if]
      simp [collectApps]
  | «let» t xs body =>
      rw [introExp_let]
      simp [collectApps]
  | raise t body =>
      rw [introExp_raise]
      simp [collectApps]
  | handle t body handler =>
      rw [introExp_handle]
      simp [collectApps]
  | tick t body =>
      rw [introExp_tick]
      simp [collectApps]
  | call t ticks location args =>
      rw [introExp_call]
      simp [collectApps]
  | app t loc body more =>
      cases loc with
      | some l =>
          rw [introExp_app_some]
          simp [collectApps]
      | none => exact absurd rfl (h t body more)
  | fn name loc fvs arity body =>
      cases loc with
      | some l =>
          rw [introExp_fn_location]
          simp [collectApps]
      | none =>
          cases fvs with
          | some v =>
              rw [introExp_fn_vars]
              simp [collectApps]
          | none =>
              rw [introExp_fn_none]
              simp [collectApps]
  | letrec names loc fvs funs body =>
      cases loc with
      | some l =>
          rw [introExp_letrec_location]
          simp [collectApps]
      | none =>
          cases fvs with
          | some v =>
              rw [introExp_letrec_vars]
              simp [collectApps]
          | none =>
              rw [introExp_letrec_none]
              simp [collectApps]
  | op t operator args =>
      rw [introExp_op]
      simp [collectApps]

/-- HOL `collect_apps_idem` (`clos_mtiScript.sml:206`): collecting applications
    from the transformed arguments and head leaves both unchanged. The source's
    `HD (intro_multi max_app [e'])` is the single transformed expression, which
    the total view writes as `introExp maxApp e'`. -/
@[hol "cakeml/compiler/backend/clos_mtiScript.sml" "collect_apps_idem"]
theorem collectApps_idem (maxApp : Nat) (args : List Exp) (e : Exp)
    (args' : List Exp) (e' : Exp)
    (h : collectApps maxApp args e = (args', e')) :
    collectApps maxApp (introList maxApp args') (introExp maxApp e') =
      (introList maxApp args', introExp maxApp e') := by
  revert args e args' e' h
  refine collectApps.induct maxApp (fun args e => ∀ args' e',
    collectApps maxApp args e = (args', e') →
      collectApps maxApp (introList maxApp args') (introExp maxApp e') =
        (introList maxApp args', introExp maxApp e')) ?_ ?_ ?_
  · intro args t body more cond ih args' e' run
    simp only [collectApps, cond, ite_true] at run
    exact ih args' e' run
  · intro args t body more cond args' e' run
    simp only [collectApps, cond, ite_false, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    cases hca : collectApps maxApp more body with
    | mk collected head =>
      have moreLe := collect_apps_more maxApp more body collected head hca.symm
      rw [introExp_app_none]
      simp only [hca]
      have big : ¬ ((introList maxApp args).length + (introList maxApp collected).length
          ≤ maxApp) := by
        rw [introList_length, introList_length]
        omega
      simp only [collectApps, big, ite_false]
  · intro args e other args' e' run
    simp only [collectApps] at run
    obtain ⟨rfl, rfl⟩ := run
    exact collectApps_introExp_of_notAppNone maxApp args e other

/-- Flapjack infrastructure: list-level idempotence from pointwise idempotence. -/
theorem introList_idem_of (maxApp : Nat) (es : List Exp)
    (h : ∀ x ∈ es, introExp maxApp (introExp maxApp x) = introExp maxApp x) :
    introList maxApp (introList maxApp es) = introList maxApp es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    simp only [introList, List.map_cons]
    rw [h x (by simp)]
    have tail := ih (by
      intro y member
      exact h y (by simp [member]))
    simp only [introList] at tail ⊢
    rw [tail]

/-- Flapjack infrastructure: idempotence of one function's collection step. -/
theorem introFun_idem_of (maxApp arity : Nat) (body : Exp)
    (h : introExp maxApp (introExp maxApp (collectArgs maxApp arity body).2) =
      introExp maxApp (collectArgs maxApp arity body).2) :
    introFun maxApp (introFun maxApp (arity, body)) = introFun maxApp (arity, body) := by
  cases hca : collectArgs maxApp arity body with
  | mk a' b' =>
    simp only [hca] at h
    have inner : introFun maxApp (arity, body) = (a', introExp maxApp b') := by
      simp only [introFun, hca]
    rw [inner]
    simp only [introFun]
    rw [collectArgs_idem maxApp arity body a' b' hca]
    dsimp only
    rw [h]

/-- Flapjack infrastructure: idempotence of the function-list collection step. -/
theorem introFuns_idem_of (maxApp : Nat) (funs : List (Nat × Exp))
    (h : ∀ p ∈ funs,
      introExp maxApp (introExp maxApp (collectArgs maxApp p.1 p.2).2) =
        introExp maxApp (collectArgs maxApp p.1 p.2).2) :
    (funs.map (introFun maxApp)).map (introFun maxApp) = funs.map (introFun maxApp) := by
  induction funs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons]
    rw [ih (by
      intro q member
      exact h q (by simp [member]))]
    rw [introFun_idem_of maxApp p.1 p.2 (h p (by simp))]

/-- Flapjack infrastructure: the total traversal is idempotent on expressions,
by strong induction on the traversal budget.

Budget disclosure (Q27): HOL proves the list-level `intro_multi_idem` in 22
lines with `ho_match_mp_tac intro_multi_ind`, whose well-founded recursion
induction already covers every subexpression *and* every argument list
derived from the expression. Lean's `Exp` is a nested inductive, so its
generated recursor only reaches direct fields; the collecting clauses
(`collectApps`/`collectArgs`) can return subexpressions that are not direct
fields of the current constructor, so the induction has to be a strong
induction on `expBudget`, with the list and function-list statements derived
from the pointwise expression statement. That makes this proof roughly eight
times HOL's script; it is disclosed here, in the `intro_multi_idem` manifest
row and in the progress file. -/
theorem introExp_idem (maxApp : Nat) (e : Exp) :
    introExp maxApp (introExp maxApp e) = introExp maxApp e := by
  have main : ∀ n, ∀ e, expBudget e ≤ n →
      introExp maxApp (introExp maxApp e) = introExp maxApp e := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro e hb
      have ihOf : ∀ x, expBudget x < expBudget e →
          introExp maxApp (introExp maxApp x) = introExp maxApp x :=
        fun x hx => ih (expBudget x) (by omega) x (Nat.le_refl _)
      cases e with
      | var t i =>
          rw [introExp_var, introExp_var]
      | ifThenElse t x y z =>
          have hx := ihOf x (by
            simp only [expBudget]
            omega)
          have hy := ihOf y (by
            simp only [expBudget]
            omega)
          have hz := ihOf z (by
            simp only [expBudget]
            omega)
          rw [introExp_if, introExp_if, hx, hy, hz]
      | «let» t xs body =>
          have hb := ihOf body (by
            simp only [expBudget]
            omega)
          have hs := introList_idem_of maxApp xs (by
            intro x member
            exact ihOf x (by
              have := member_budget_lt xs x member
              simp only [expBudget]
              omega))
          rw [introExp_let, introExp_let, hs, hb]
      | raise t body =>
          have hb := ihOf body (by
            simp only [expBudget]
            omega)
          rw [introExp_raise, introExp_raise, hb]
      | handle t body handler =>
          have hb := ihOf body (by
            simp only [expBudget]
            omega)
          have hh := ihOf handler (by
            simp only [expBudget]
            omega)
          rw [introExp_handle, introExp_handle, hb, hh]
      | tick t body =>
          have hb := ihOf body (by
            simp only [expBudget]
            omega)
          rw [introExp_tick, introExp_tick, hb]
      | call t ticks location args =>
          have hs := introList_idem_of maxApp args (by
            intro x member
            exact ihOf x (by
              have := member_budget_lt args x member
              simp only [expBudget]
              omega))
          rw [introExp_call, introExp_call, hs]
      | app t loc body more =>
          cases loc with
          | some l =>
              have hb := ihOf body (by
                simp only [expBudget]
                omega)
              have hs := introList_idem_of maxApp more (by
                intro x member
                exact ihOf x (by
                  have := member_budget_lt more x member
                  simp only [expBudget]
                  omega))
              rw [introExp_app_some, introExp_app_some, hb, hs]
          | none =>
              cases hca : collectApps maxApp more body with
              | mk collected head =>
                  have hbudget := collectApps_budget maxApp more body
                  simp only [hca] at hbudget
                  have hhead := ihOf head (by
                    simp only [expBudget]
                    omega)
                  have hcol := introList_idem_of maxApp collected (by
                    intro x member
                    have := member_budget_lt collected x member
                    exact ihOf x (by
                      simp only [expBudget]
                      omega))
                  rw [introExp_app_none]
                  rw [hca]
                  dsimp only
                  rw [introExp_app_none]
                  rw [collectApps_idem maxApp more body collected head hca]
                  dsimp only
                  rw [hhead, hcol]
      | fn name loc fvs arity body =>
          cases loc with
          | some l =>
              have hb := ihOf body (by
                simp only [expBudget]
                omega)
              rw [introExp_fn_location, introExp_fn_location, hb]
          | none =>
              cases fvs with
              | some v =>
                  have hb := ihOf body (by
                    simp only [expBudget]
                    omega)
                  rw [introExp_fn_vars, introExp_fn_vars, hb]
              | none =>
                  cases hca : collectArgs maxApp arity body with
                  | mk a' b' =>
                      have hbudget := collectArgs_budget maxApp arity body
                      simp only [hca] at hbudget
                      have hb := ihOf b' (by
                        simp only [expBudget]
                        omega)
                      rw [introExp_fn_none]
                      rw [hca]
                      dsimp only
                      rw [introExp_fn_none]
                      rw [collectArgs_idem maxApp arity body a' b' hca]
                      dsimp only
                      rw [hb]
      | letrec names loc fvs funs body =>
          cases loc with
          | some l =>
              have hb := ihOf body (by
                simp only [expBudget]
                omega)
              rw [introExp_letrec_location, introExp_letrec_location, hb]
          | none =>
              cases fvs with
              | some v =>
                  have hb := ihOf body (by
                    simp only [expBudget]
                    omega)
                  rw [introExp_letrec_vars, introExp_letrec_vars, hb]
              | none =>
                  have hb := ihOf body (by
                    simp only [expBudget]
                    omega)
                  have hfuns := introFuns_idem_of maxApp funs (by
                    intro p member
                    have hbudget := collectArgs_budget maxApp p.1 p.2
                    have hsmall := fun_member_budget_lt funs p.1 p.2 member
                    exact ihOf (collectArgs maxApp p.1 p.2).2 (by
                      simp only [expBudget]
                      omega))
                  rw [introExp_letrec_none, introExp_letrec_none, hfuns, hb]
      | op t operator args =>
          have hs := introList_idem_of maxApp args (by
            intro x member
            exact ihOf x (by
              have := member_budget_lt args x member
              simp only [expBudget]
              omega))
          rw [introExp_op, introExp_op, hs]
  exact main (expBudget e) e (Nat.le_refl _)

/-- HOL `intro_multi_idem` (`clos_mtiScript.sml:234`): the multi-argument
    traversal is idempotent on expression lists. -/
@[hol "cakeml/compiler/backend/clos_mtiScript.sml" "intro_multi_idem"]
theorem introList_idem (maxApp : Nat) (es : List Exp) :
    introList maxApp (introList maxApp es) = introList maxApp es :=
  introList_idem_of maxApp es (fun x _ => introExp_idem maxApp x)

end Flapjack.Compiler.Backend.ClosMti
