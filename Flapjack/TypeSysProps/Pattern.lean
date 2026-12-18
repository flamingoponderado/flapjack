module

public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.TypeSystemHOL.Patterns

@[expose] public section

/-! Free-variable bounds for declarative pattern typing. -/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.AstHOL

/-- Pattern and pattern-list typing contain only permitted free variables. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_p_freevars"]
theorem typePFreevars :
    (∀ tvs env p t bindings, TypeP tvs env p t bindings →
      checkFreevars tvs [] t = true ∧ (bindings.map Prod.snd).all (checkFreevars tvs []) = true) ∧
    (∀ tvs env ps ts bindings, TypePs tvs env ps ts bindings →
      ts.all (checkFreevars tvs []) = true ∧ (bindings.map Prod.snd).all (checkFreevars tvs []) = true) := by
  constructor <;> intro tvs env p t bindings typed
  all_goals
    first
    | refine TypeP.rec (motive_1 := fun p t bindings _ =>
          checkFreevars tvs [] t = true ∧ (bindings.map Prod.snd).all (checkFreevars tvs []) = true)
        (motive_2 := fun ps ts bindings _ =>
          ts.all (checkFreevars tvs []) = true ∧ (bindings.map Prod.snd).all (checkFreevars tvs []) = true)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypePs.rec (motive_1 := fun p t bindings _ =>
          checkFreevars tvs [] t = true ∧ (bindings.map Prod.snd).all (checkFreevars tvs []) = true)
        (motive_2 := fun ps ts bindings _ =>
          ts.all (checkFreevars tvs []) = true ∧ (bindings.map Prod.snd).all (checkFreevars tvs []) = true)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    all_goals try simp_all [checkFreevars, checkFreevarsListEqAll, Ttup, Tref,
      Tint, Tchar, Tstring, Tword8, Tword64, List.all_append]
    all_goals intros; constructor <;> assumption

/-- Flapjack infrastructure: `TypeP`/`TypePs` read only the type-abbreviation and
constructor namespaces, so replacing the value namespace `.v` gives the same
derivations. -/
private theorem typeP_envV (tvs : Nat) (tenv : TypeEnv) (tenvV : TenvVal) :
    (∀ (p : Pat) (t : SemanticT) (bindings : List (MlString × SemanticT)),
        TypeP tvs tenv p t bindings → TypeP tvs { tenv with v := tenvV } p t bindings) ∧
    ∀ (ps : List Pat) (ts : List SemanticT) (bindings : List (MlString × SemanticT)),
        TypePs tvs tenv ps ts bindings → TypePs tvs { tenv with v := tenvV } ps ts bindings := by
  constructor
  · intro p t bindings h
    refine TypeP.rec
      (motive_1 := fun p t bindings _ => TypeP tvs { tenv with v := tenvV } p t bindings)
      (motive_2 := fun ps ts bindings _ => TypePs tvs { tenv with v := tenvV } ps ts bindings)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals first
      | (intro t free
         exact TypeP.any tvs { tenv with v := tenvV } t free)
      | (intro name t free
         exact TypeP.var tvs { tenv with v := tenvV } name t free)
      | (intro n
         exact TypeP.intLit tvs { tenv with v := tenvV } n)
      | (intro c
         exact TypeP.charLit tvs { tenv with v := tenvV } c)
      | (intro s
         exact TypeP.stringLit tvs { tenv with v := tenvV } s)
      | (intro w
         exact TypeP.word8Lit tvs { tenv with v := tenvV } w)
      | (intro w
         exact TypeP.word64Lit tvs { tenv with v := tenvV } w)
      | (intro name ps types params id args bindings free arity typed lookup ih
         exact TypeP.constructor tvs { tenv with v := tenvV } name ps types params id args
           bindings free arity ih lookup)
      | (intro ps types bindings typed ih
         exact TypeP.tuple tvs { tenv with v := tenvV } ps types bindings ih)
      | (intro p t bindings typed ih
         exact TypeP.reference tvs { tenv with v := tenvV } p t bindings ih)
      | (intro p name t bindings typed ih
         exact TypeP.asPattern tvs { tenv with v := tenvV } p name t bindings ih)
      | (intro p t bindings free names typed ih
         exact TypeP.annotation tvs { tenv with v := tenvV } p t bindings free names ih)
      | (exact TypePs.nil tvs { tenv with v := tenvV })
      | (intro p ps t ts bindings rest head tail ih1 ih2
         exact TypePs.cons tvs { tenv with v := tenvV } p ps t ts bindings rest ih1 ih2)
  · intro ps ts bindings h
    refine TypePs.rec
      (motive_1 := fun p t bindings _ => TypeP tvs { tenv with v := tenvV } p t bindings)
      (motive_2 := fun ps ts bindings _ => TypePs tvs { tenv with v := tenvV } ps ts bindings)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals first
      | (intro t free
         exact TypeP.any tvs { tenv with v := tenvV } t free)
      | (intro name t free
         exact TypeP.var tvs { tenv with v := tenvV } name t free)
      | (intro n
         exact TypeP.intLit tvs { tenv with v := tenvV } n)
      | (intro c
         exact TypeP.charLit tvs { tenv with v := tenvV } c)
      | (intro s
         exact TypeP.stringLit tvs { tenv with v := tenvV } s)
      | (intro w
         exact TypeP.word8Lit tvs { tenv with v := tenvV } w)
      | (intro w
         exact TypeP.word64Lit tvs { tenv with v := tenvV } w)
      | (intro name ps types params id args bindings free arity typed lookup ih
         exact TypeP.constructor tvs { tenv with v := tenvV } name ps types params id args
           bindings free arity ih lookup)
      | (intro ps types bindings typed ih
         exact TypeP.tuple tvs { tenv with v := tenvV } ps types bindings ih)
      | (intro p t bindings typed ih
         exact TypeP.reference tvs { tenv with v := tenvV } p t bindings ih)
      | (intro p name t bindings typed ih
         exact TypeP.asPattern tvs { tenv with v := tenvV } p name t bindings ih)
      | (intro p t bindings free names typed ih
         exact TypeP.annotation tvs { tenv with v := tenvV } p t bindings free names ih)
      | (exact TypePs.nil tvs { tenv with v := tenvV })
      | (intro p ps t ts bindings rest head tail ih1 ih2
         exact TypePs.cons tvs { tenv with v := tenvV } p ps t ts bindings rest ih1 ih2)

/-- Original `type_p_tenvV_indep`: pattern typing is independent of the value
namespace `env.v`. Both judgments read only `env.t` and `env.c`, so replacing
`.v` gives the same derivations in both directions. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_p_tenvV_indep"]
theorem typeP_tenvV_indep :
    (∀ (p : Pat) (tvs : Nat) (tenv : TypeEnv) (t : SemanticT)
        (bindings : List (MlString × SemanticT)) (tenvV : TenvVal),
      TypeP tvs tenv p t bindings ↔ TypeP tvs { tenv with v := tenvV } p t bindings) ∧
    ∀ (ps : List Pat) (tvs : Nat) (tenv : TypeEnv) (ts : List SemanticT)
        (bindings : List (MlString × SemanticT)) (tenvV : TenvVal),
      TypePs tvs tenv ps ts bindings ↔ TypePs tvs { tenv with v := tenvV } ps ts bindings := by
  constructor
  · intro p tvs tenv t bindings tenvV
    constructor
    · intro h
      exact (typeP_envV tvs tenv tenvV).1 p t bindings h
    · intro h
      exact (typeP_envV tvs { tenv with v := tenvV } tenv.v).1 p t bindings h
  · intro ps tvs tenv ts bindings tenvV
    constructor
    · intro h
      exact (typeP_envV tvs tenv tenvV).2 ps ts bindings h
    · intro h
      exact (typeP_envV tvs { tenv with v := tenvV } tenv.v).2 ps ts bindings h

end Flapjack.TypeSysProps

