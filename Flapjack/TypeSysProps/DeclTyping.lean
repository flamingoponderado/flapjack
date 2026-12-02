module

public import Flapjack.TypeSystemHOL.Declarations

@[expose] public section

/-!
# Declaration typing ignores the uniqueness flag

Counterpart of `typeSysPropsScript.sml`'s `type_d_check_uniq`: a derivation that
type-checks with the uniqueness check on also type-checks with it off. Each
constructor is rebuilt with `extra := false`; the `extra = true → …` premises
become vacuous, discharged by `absurd` on `false = true`.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.AstHOL

/-- Flapjack infrastructure: every `type_d`/`type_ds` derivation with the
uniqueness flag set also holds with it cleared. -/
private theorem typeD_false :
    (∀ (env : TypeEnv) (d : Dec) (ids : TypeIds) (newEnv : TypeEnv),
      TypeD true env d ids newEnv → TypeD false env d ids newEnv) ∧
    ∀ (env : TypeEnv) (ds : List Dec) (ids : TypeIds) (newEnv : TypeEnv),
      TypeDs true env ds ids newEnv → TypeDs false env ds ids newEnv := by
  constructor
  · intro env d ids newEnv h
    refine TypeD.rec (motive_1 := fun env d ids newEnv _ => TypeD false env d ids newEnv)
      (motive_2 := fun env ds ids newEnv _ => TypeDs false env ds ids newEnv)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro tvs env p e t bindings loc value distinct pattern expression principal
      exact TypeD.value false tvs env p e t bindings loc value distinct pattern expression
        (fun h => absurd h (by decide))
    · intro env p e t bindings loc restricted distinct pattern expression
      exact TypeD.monomorphic false env p e t bindings loc
        (fun h => absurd h (by decide)) distinct pattern expression
    · intro env funs bindings tvs loc typed principal
      exact TypeD.recursive false env funs bindings tvs loc typed
        (fun h => absurd h (by decide))
    · intro env defs ids newTypes loc distinct fresh valid arity types
      exact TypeD.datatype false env defs ids newTypes loc distinct fresh valid arity types
    · intro env tvs name t loc free names distinct
      exact TypeD.abbreviation false env tvs name t loc free names distinct
    · intro env name ts loc free names
      exact TypeD.exception false env name ts loc free names
    · intro env name ds ids newEnv typed ih
      exact TypeD.module_ false env name ds ids newEnv ih
    · intro env privateDs publicDs env₁ env₂ ids₁ ids₂ first second disjoint ih1 ih2
      exact TypeD.local_ false env privateDs publicDs env₁ env₂ ids₁ ids₂ ih1 ih2 disjoint
    · intro env
      exact TypeDs.nil false env
    · intro env d ds env₁ env₂ ids₁ ids₂ head tail disjoint ih1 ih2
      exact TypeDs.cons false env d ds env₁ env₂ ids₁ ids₂ ih1 ih2 disjoint
  · intro env ds ids newEnv h
    refine TypeDs.rec (motive_1 := fun env d ids newEnv _ => TypeD false env d ids newEnv)
      (motive_2 := fun env ds ids newEnv _ => TypeDs false env ds ids newEnv)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro tvs env p e t bindings loc value distinct pattern expression principal
      exact TypeD.value false tvs env p e t bindings loc value distinct pattern expression
        (fun h => absurd h (by decide))
    · intro env p e t bindings loc restricted distinct pattern expression
      exact TypeD.monomorphic false env p e t bindings loc
        (fun h => absurd h (by decide)) distinct pattern expression
    · intro env funs bindings tvs loc typed principal
      exact TypeD.recursive false env funs bindings tvs loc typed
        (fun h => absurd h (by decide))
    · intro env defs ids newTypes loc distinct fresh valid arity types
      exact TypeD.datatype false env defs ids newTypes loc distinct fresh valid arity types
    · intro env tvs name t loc free names distinct
      exact TypeD.abbreviation false env tvs name t loc free names distinct
    · intro env name ts loc free names
      exact TypeD.exception false env name ts loc free names
    · intro env name ds ids newEnv typed ih
      exact TypeD.module_ false env name ds ids newEnv ih
    · intro env privateDs publicDs env₁ env₂ ids₁ ids₂ first second disjoint ih1 ih2
      exact TypeD.local_ false env privateDs publicDs env₁ env₂ ids₁ ids₂ ih1 ih2 disjoint
    · intro env
      exact TypeDs.nil false env
    · intro env d ds env₁ env₂ ids₁ ids₂ head tail disjoint ih1 ih2
      exact TypeDs.cons false env d ds env₁ env₂ ids₁ ids₂ ih1 ih2 disjoint

/-- Original `type_d_check_uniq`: a derivation accepted with the uniqueness check
enabled is also accepted with it disabled. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_d_check_uniq"]
theorem typeDCheckUniq :
    (∀ (check : Bool) (env : TypeEnv) (d : Dec) (ids : TypeIds) (newEnv : TypeEnv),
      TypeD check env d ids newEnv → TypeD false env d ids newEnv) ∧
    ∀ (check : Bool) (env : TypeEnv) (ds : List Dec) (ids : TypeIds) (newEnv : TypeEnv),
      TypeDs check env ds ids newEnv → TypeDs false env ds ids newEnv := by
  constructor
  · intro check env d ids newEnv h
    cases check
    · exact h
    · exact typeD_false.1 env d ids newEnv h
  · intro check env ds ids newEnv h
    cases check
    · exact h
    · exact typeD_false.2 env ds ids newEnv h

end Flapjack.TypeSysProps
