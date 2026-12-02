module

public import Flapjack.TypeSysProps.Pattern
public import Flapjack.TypeSysProps.TenvValExp

@[expose] public section

/-!
# Pattern typing preserves local-environment well-formedness

Counterpart of `typeSysPropsScript.sml`'s `type_p_bvl`: binding the variables a
pattern derivation introduces keeps a well-formed local value environment
well-formed.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.AstHOL
open Flapjack.TypeSoundInvariants

/-- Original `type_p_bvl`: a pattern derivation's bindings preserve local
well-formedness when bound into any well-formed local environment. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_p_bvl"]
theorem typeP_bvl :
    (∀ (tvs : Nat) (tenvC : TypeEnv) (p : Pat) (t : SemanticT)
        (bindings : List (MlString × SemanticT)),
      TypeP tvs tenvC p t bindings →
        ∀ (tenv' : TenvValExp), tenvValExpOk tenv' →
          tenvValExpOk (bindVarList tvs bindings tenv')) ∧
    ∀ (tvs : Nat) (tenvC : TypeEnv) (ps : List Pat) (ts : List SemanticT)
        (bindings : List (MlString × SemanticT)),
      TypePs tvs tenvC ps ts bindings →
        ∀ (tenv' : TenvValExp), tenvValExpOk tenv' →
          tenvValExpOk (bindVarList tvs bindings tenv') := by
  constructor
  · intro tvs tenvC p t bindings h
    refine TypeP.rec
      (motive_1 := fun p t bindings _ =>
        ∀ (tenv' : TenvValExp), tenvValExpOk tenv' → tenvValExpOk (bindVarList tvs bindings tenv'))
      (motive_2 := fun ps ts bindings _ =>
        ∀ (tenv' : TenvValExp), tenvValExpOk tenv' → tenvValExpOk (bindVarList tvs bindings tenv'))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t free tenv' hok
      simpa [bindVarList] using hok
    · intro name t free tenv' hok
      simp only [bindVarList, tenvValExpOk]
      exact ⟨checkFreevarsAdd tvs [] t free (tvs + numTvs tenv') (by omega), hok⟩
    · intro n tenv' hok
      simpa [bindVarList] using hok
    · intro c tenv' hok
      simpa [bindVarList] using hok
    · intro s tenv' hok
      simpa [bindVarList] using hok
    · intro w tenv' hok
      simpa [bindVarList] using hok
    · intro w tenv' hok
      simpa [bindVarList] using hok
    · intro name ps types params id args bindings free arity typed lookup ih
      exact ih
    · intro ps types bindings typed ih
      exact ih
    · intro p t bindings typed ih
      exact ih
    · intro p name t bindings typed ih tenv' hok
      rw [bindVarList_append]
      have hfree := (typePFreevars.1 tvs tenvC p t bindings typed).1
      have envOk : tenvValExpOk (bindVarList tvs [(name, t)] tenv') := by
        simp only [bindVarList, tenvValExpOk]
        exact ⟨checkFreevarsAdd tvs [] t hfree (tvs + numTvs tenv') (by omega), hok⟩
      exact ih _ envOk
    · intro p t bindings free names typed ih
      exact ih
    · intro tenv' hok
      simpa [bindVarList] using hok
    · intro p ps t ts bindings rest head tail ih1 ih2 tenv' hok
      rw [bindVarList_append]
      exact ih2 _ (ih1 _ hok)
  · intro tvs tenvC ps ts bindings h
    refine TypePs.rec
      (motive_1 := fun p t bindings _ =>
        ∀ (tenv' : TenvValExp), tenvValExpOk tenv' → tenvValExpOk (bindVarList tvs bindings tenv'))
      (motive_2 := fun ps ts bindings _ =>
        ∀ (tenv' : TenvValExp), tenvValExpOk tenv' → tenvValExpOk (bindVarList tvs bindings tenv'))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t free tenv' hok
      simpa [bindVarList] using hok
    · intro name t free tenv' hok
      simp only [bindVarList, tenvValExpOk]
      exact ⟨checkFreevarsAdd tvs [] t free (tvs + numTvs tenv') (by omega), hok⟩
    · intro n tenv' hok
      simpa [bindVarList] using hok
    · intro c tenv' hok
      simpa [bindVarList] using hok
    · intro s tenv' hok
      simpa [bindVarList] using hok
    · intro w tenv' hok
      simpa [bindVarList] using hok
    · intro w tenv' hok
      simpa [bindVarList] using hok
    · intro name ps types params id args bindings free arity typed lookup ih
      exact ih
    · intro ps types bindings typed ih
      exact ih
    · intro p t bindings typed ih
      exact ih
    · intro p name t bindings typed ih tenv' hok
      rw [bindVarList_append]
      have hfree := (typePFreevars.1 tvs tenvC p t bindings typed).1
      have envOk : tenvValExpOk (bindVarList tvs [(name, t)] tenv') := by
        simp only [bindVarList, tenvValExpOk]
        exact ⟨checkFreevarsAdd tvs [] t hfree (tvs + numTvs tenv') (by omega), hok⟩
      exact ih _ envOk
    · intro p t bindings free names typed ih
      exact ih
    · intro tenv' hok
      simpa [bindVarList] using hok
    · intro p ps t ts bindings rest head tail ih1 ih2 tenv' hok
      rw [bindVarList_append]
      exact ih2 _ (ih1 _ hok)

end Flapjack.TypeSysProps
