module

public import Flapjack.TypeSystemHOL.Environments
public import Flapjack.TypeSystemHOL.TypeNames

@[expose] public section

/-!
# de Bruijn substitution composition

Counterpart of `typeSysPropsScript.sml`'s `deBruijn_subst2`: substituting then
de Bruijn-substituting is the same as de Bruijn-substituting the substituted
types. The mutual helper `deBruijnSubst2_aux` proves the type and list forms
together; two bridges connect the mutual-recursion list helpers with the
`.map` forms used in the HOL statement.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString

/-- Flapjack infrastructure: the mutual-recursion list helper is the mapped
pointwise substitution. -/
theorem deBruijnSubstList_eq_map (skip : Nat) (repl ts : List SemanticT) :
    deBruijnSubstList skip repl ts = ts.map (deBruijnSubst skip repl) := by
  induction ts with
  | nil => simp [deBruijnSubstList]
  | cons t ts ih => simp [deBruijnSubstList, ih]

/-- Flapjack infrastructure: the mutual-recursion list checker is the mapped
pointwise check (`EVERY`). -/
theorem checkFreevarsList_eq_all (dbmax : Nat) (tvs : List MlString)
    (ts : List SemanticT) : checkFreevarsList dbmax tvs ts = ts.all (checkFreevars dbmax tvs) := by
  induction ts with
  | nil => simp [checkFreevarsList]
  | cons t ts ih => simp [checkFreevarsList, ih]

/-- Flapjack mutual helper for `deBruijn_subst2`: substituting then de
Bruijn-substituting is de Bruijn-substituting the substituted types. Stated
with the mutual-recursion list helper so the induction lines up. -/
theorem deBruijnSubst2_aux (sk : Nat) (targs targs' : List SemanticT) :
    (∀ (t : SemanticT), checkFreevars targs.length [] t = true →
        deBruijnSubst sk (targs'.map (deBruijnInc 0 sk)) (deBruijnSubst 0 targs t) =
          deBruijnSubst 0 (targs.map (deBruijnSubst sk (targs'.map (deBruijnInc 0 sk)))) t)
    ∧ ∀ (ts : List SemanticT), checkFreevarsList targs.length [] ts = true →
        deBruijnSubstList sk (targs'.map (deBruijnInc 0 sk)) (deBruijnSubstList 0 targs ts) =
          deBruijnSubstList 0 (targs.map (deBruijnSubst sk (targs'.map (deBruijnInc 0 sk))))
            ts := by
  generalize htargs'' : targs'.map (deBruijnInc 0 sk) = targs''
  refine deBruijnSubst.mutual_induct 0 targs
    (fun (t : SemanticT) => checkFreevars targs.length [] t = true →
      deBruijnSubst sk targs'' (deBruijnSubst 0 targs t) =
        deBruijnSubst 0 (targs.map (deBruijnSubst sk targs'')) t)
    (fun (ts : List SemanticT) => checkFreevarsList targs.length [] ts = true →
      deBruijnSubstList sk targs'' (deBruijnSubstList 0 targs ts) =
        deBruijnSubstList 0 (targs.map (deBruijnSubst sk targs'')) ts) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro tv _
    simp [deBruijnSubst]
  · intro n hcase _
    simp only [checkFreevars, decide_eq_true_eq] at *
    simp only [deBruijnSubst]
    rw [dite_eq_left hcase]
    rw [dite_eq_left (by
      rw [List.length_map]
      omega)]
    simp [List.getElem_map]
  · intro n hcase1 hcase2 _
    simp only [checkFreevars, decide_eq_true_eq] at *
    omega
  · intro n hcase1 hcase2 _
    simp only [checkFreevars, decide_eq_true_eq] at *
    omega
  · intro ts id ih hck
    simp only [checkFreevars] at hck
    have hlist := ih hck
    simp [deBruijnSubst]
    exact hlist
  · intro _
    simp [deBruijnSubstList]
  · intro t ts ih1 ih2 hck
    simp only [checkFreevarsList, Bool.and_eq_true] at hck
    obtain ⟨h1, h2⟩ := hck
    have e1 := ih1 h1
    have e2 := ih2 h2
    simp only [deBruijnSubstList]
    rw [e1, e2]

/-- Original `deBruijn_subst2`: substituting then de Bruijn-substituting is
de Bruijn-substituting the substituted types, for a type and for a list. HOL's
`EVERY (check_freevars ...) ts` premise is rendered as `ts.all (...)`; the
vacuous HOL binders `tvs'` are kept at independent types `α`/`β`. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_subst2"]
theorem deBruijnSubst2 {α β : Type} :
    (∀ (t : SemanticT) (sk : Nat) (targs targs' : List SemanticT) (_tvs' : α),
        checkFreevars targs.length [] t = true →
        deBruijnSubst sk (targs'.map (deBruijnInc 0 sk)) (deBruijnSubst 0 targs t) =
          deBruijnSubst 0 (targs.map (deBruijnSubst sk (targs'.map (deBruijnInc 0 sk)))) t)
    ∧ ∀ (ts : List SemanticT) (sk : Nat) (targs targs' : List SemanticT) (_tvs' : β),
        ts.all (checkFreevars targs.length []) = true →
        (ts.map (deBruijnSubst 0 targs)).map (deBruijnSubst sk (targs'.map (deBruijnInc 0 sk))) =
          ts.map
            (deBruijnSubst 0 (targs.map (deBruijnSubst sk (targs'.map (deBruijnInc 0 sk))))) := by
  constructor
  · intro t sk targs targs' _tvs' hck
    exact (deBruijnSubst2_aux sk targs targs').1 t hck
  · intro ts sk targs targs' _tvs' hck
    have hcl : checkFreevarsList targs.length [] ts = true := by
      rw [checkFreevarsList_eq_all]
      exact hck
    have h := (deBruijnSubst2_aux sk targs targs').2 ts hcl
    rwa [deBruijnSubstList_eq_map, deBruijnSubstList_eq_map, deBruijnSubstList_eq_map] at h

/-- Flapjack mutual helper for `deBuijn_inc_lem1`: the type and list forms
    together, so the nested `List SemanticT` recursion lines up. -/
private theorem deBruijnInc_lem1_aux (sk i2 : Nat) :
    (∀ (t : SemanticT) (i1 : Nat),
        deBruijnInc sk i1 (deBruijnInc 0 (sk + i2) t) =
          deBruijnInc 0 (i1 + (sk + i2)) t) ∧
      ∀ (ts : List SemanticT) (i1 : Nat),
        deBruijnIncList sk i1 (deBruijnIncList 0 (sk + i2) ts) =
          deBruijnIncList 0 (i1 + (sk + i2)) ts := by
  refine deBruijnInc.mutual_induct
    (fun (t : SemanticT) => ∀ (i1 : Nat),
      deBruijnInc sk i1 (deBruijnInc 0 (sk + i2) t) = deBruijnInc 0 (i1 + (sk + i2)) t)
    (fun (ts : List SemanticT) => ∀ (i1 : Nat),
      deBruijnIncList sk i1 (deBruijnIncList 0 (sk + i2) ts) =
        deBruijnIncList 0 (i1 + (sk + i2)) ts) ?_ ?_ ?_ ?_ ?_
  · intro tv i1
    simp [deBruijnInc]
  · intro n i1
    simp only [deBruijnInc, Nat.not_lt_zero, ite_eq_right not_false]
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  · intro ts id ih i1
    simp only [deBruijnInc, ih i1]
  · intro i1
    simp [deBruijnIncList]
  · intro t ts iht ihts i1
    simp only [deBruijnIncList, iht i1, ihts i1]

/-- Original `deBuijn_inc_lem1` (`[local]` in HOL): incrementing twice composes
    the amounts when the inner increment skips nothing. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBuijn_inc_lem1"]
theorem deBruijnInc_lem1 (sk i2 : Nat) (t : SemanticT) (i1 : Nat) :
    deBruijnInc sk i1 (deBruijnInc 0 (sk + i2) t) =
      deBruijnInc 0 (i1 + (sk + i2)) t :=
  (deBruijnInc_lem1_aux sk i2).1 t i1

/-- Flapjack infrastructure: the mutual-recursion list helper is the mapped
    pointwise increment. -/
theorem deBruijnIncList_eq_map (skip amount : Nat) (ts : List SemanticT) :
    deBruijnIncList skip amount ts = ts.map (deBruijnInc skip amount) := by
  induction ts with
  | nil => simp [deBruijnIncList]
  | cons t ts ih => simp [deBruijnIncList, ih]

/-- Original `type_e_subst_lem5` (`[local]` in HOL): incrementing after a
    substitution is the substitution of the incremented type, with the
    replacement list shifted by the same amount. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_e_subst_lem5"]
theorem type_e_subst_lem5 :
    (∀ (t : SemanticT) (n inc n' : Nat) (targs : List SemanticT),
        deBruijnInc n inc
            (deBruijnSubst (n + n') (targs.map (deBruijnInc 0 (n + n'))) t) =
          deBruijnSubst (n + inc + n') (targs.map (deBruijnInc 0 (n + inc + n')))
            (deBruijnInc n inc t)) ∧
      ∀ (ts : List SemanticT) (n inc n' : Nat) (targs : List SemanticT),
        (ts.map (deBruijnSubst (n + n') (targs.map (deBruijnInc 0 (n + n'))))).map
            (deBruijnInc n inc) =
          (ts.map (deBruijnInc n inc)).map
            (deBruijnSubst (n + inc + n') (targs.map (deBruijnInc 0 (n + inc + n')))) := by
  refine deBruijnInc.mutual_induct
    (fun (t : SemanticT) => ∀ (n inc n' : Nat) (targs : List SemanticT),
      deBruijnInc n inc
          (deBruijnSubst (n + n') (targs.map (deBruijnInc 0 (n + n'))) t) =
        deBruijnSubst (n + inc + n') (targs.map (deBruijnInc 0 (n + inc + n')))
          (deBruijnInc n inc t))
    (fun (ts : List SemanticT) => ∀ (n inc n' : Nat) (targs : List SemanticT),
      (ts.map (deBruijnSubst (n + n') (targs.map (deBruijnInc 0 (n + n'))))).map
          (deBruijnInc n inc) =
        (ts.map (deBruijnInc n inc)).map
          (deBruijnSubst (n + inc + n') (targs.map (deBruijnInc 0 (n + inc + n')))))
    ?_ ?_ ?_ ?_ ?_
  · intro tv n inc n' targs
    simp [deBruijnInc, deBruijnSubst]
  · intro x n inc n' targs
    have hinc : ∀ y : Nat, n ≤ y → deBruijnInc n inc (.varDb y) = .varDb (y + inc) := by
      intro y hy
      rw [deBruijnInc, ite_eq_right (by omega)]
    by_cases hxn : x < n
    · have h1 : ¬ (n + n' ≤ x) := by omega
      have h2 : ¬ (n + inc + n' ≤ x) := by omega
      rw [deBruijnSubst, dite_eq_right (by omega), ite_eq_right h1]
      rw [deBruijnInc, ite_eq_left hxn]
      rw [deBruijnSubst, dite_eq_right (by omega), ite_eq_right h2]
    · by_cases hnn : n + n' ≤ x
      · by_cases hin : x < (targs.map (deBruijnInc 0 (n + n'))).length + (n + n')
        · have hlen : (targs.map (deBruijnInc 0 (n + n'))).length = targs.length := by
            simp only [List.length_map]
          rw [deBruijnSubst, dite_eq_left ⟨hnn, hin⟩]
          rw [hinc x (by omega)]
          have hin2 : n + inc + n' ≤ x + inc ∧
              x + inc < (targs.map (deBruijnInc 0 (n + inc + n'))).length + (n + inc + n') := by
            have hlen2 : (targs.map (deBruijnInc 0 (n + inc + n'))).length = targs.length := by
              simp only [List.length_map]
            exact ⟨by omega, by omega⟩
          rw [deBruijnSubst, dite_eq_left hin2]
          simp only [List.getElem_map]
          have hidx : x + inc - (n + inc + n') = x - (n + n') := by omega
          rw [getElem_congr_idx hidx]
          rw [deBruijnInc_lem1 n n' (targs[x - (n + n')]'(by omega)) inc]
          have harg : inc + (n + n') = n + inc + n' := by omega
          rw [harg]
        · have hlen : (targs.map (deBruijnInc 0 (n + n'))).length = targs.length := by
            simp only [List.length_map]
          have hlen2 : (targs.map (deBruijnInc 0 (n + inc + n'))).length = targs.length := by
            simp only [List.length_map]
          have hout2 : ¬ (x + inc < (targs.map (deBruijnInc 0 (n + inc + n'))).length
              + (n + inc + n')) := by omega
          rw [deBruijnSubst, dite_eq_right (by omega), ite_eq_left hnn]
          rw [hinc x (by omega)]
          rw [deBruijnSubst, dite_eq_right (by omega), ite_eq_left (by omega : n + inc + n' ≤ x + inc)]
          rw [hinc (x - (targs.map (deBruijnInc 0 (n + n'))).length) (by omega)]
          simp only [List.length_map]
          congr 1
          omega
      · have h2 : ¬ (n + inc + n' ≤ x + inc) := by omega
        rw [deBruijnSubst, dite_eq_right (by omega), ite_eq_right hnn]
        rw [hinc x (by omega)]
        rw [deBruijnSubst, dite_eq_right (by omega), ite_eq_right h2]
  · intro ts id ih n inc n' targs
    simp only [deBruijnInc, deBruijnSubst]
    rw [deBruijnSubstList_eq_map, deBruijnIncList_eq_map, deBruijnIncList_eq_map,
      deBruijnSubstList_eq_map]
    rw [ih n inc n' targs]
  · intro n inc n' targs
    rfl
  · intro t ts iht ihts n inc n' targs
    simp only [List.map_cons, iht n inc n' targs, ihts n inc n' targs]

end Flapjack.TypeSysProps
