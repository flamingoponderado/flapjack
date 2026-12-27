module

public import Flapjack.TypeSound.Decs.Common
public import Flapjack.TypeSound.Decs.Dlet
public import Flapjack.TypeSound.Decs.Dletrec
public import Flapjack.TypeSound.Decs.List
public import Flapjack.TypeSound.Decs.Dtype
public import Flapjack.TypeSound.Decs.Dtabbrev
public import Flapjack.TypeSound.Decs.Dexn
public import Flapjack.TypeSound.Decs.Dmod
public import Flapjack.TypeSound.Decs.Dlocal

@[expose] public section

/-! Source declaration-list type soundness, assembled by the declaration
evaluation induction. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps

private theorem noCheck_denv {σ : Type} (st : State σ) (env : SemEnv Value)
    (name : VarN) : NoCheckSound st env [.denv name] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  cases htyped with
  | cons _ _ _ _ _ _ _ head _ _ => cases head

/-- Canonical-map witness for `decs_type_sound_no_check`'s constructor map
parameter. -/
theorem holFmapAsFiniteSupportParamWitness_decs_type_sound_no_check_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `decs_type_sound_no_check`'s store-typing
parameter. -/
theorem holFmapAsFiniteSupportParamWitness_decs_type_sound_no_check_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `decs_type_sound_no_check`'s extended
constructor map. -/
theorem holFmapAsFiniteSupportExistentialWitness_decs_type_sound_no_check_ctMapImpl
    (ctMapImpl : HolFiniteMapExact Stamp
      (List MlString × List SemanticT × TypeIdent)) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMapImpl)).lookup = ctMapImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMapImpl)).finiteSupport =
        ctMapImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMapImpl) = ctMapImpl := by
  cases ctMapImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map codec witness for `decs_type_sound_no_check`'s extended store
typing. -/
theorem holFmapAsFiniteSupportExistentialWitness_decs_type_sound_no_check_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).lookup = tenvSImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).finiteSupport =
        tenvSImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl) = tenvSImpl := by
  cases tenvSImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Original `decs_type_sound_no_check` (`typeSoundScript.sml:2103`): source
declaration-list evaluation without uniqueness checks preserves source typing.
The two HOL existentials are alpha-renamed `ctMapImpl` and `tenvSImpl`.
Proof length: HOL's proof has 502 nonblank lines; this proof and the untagged
case/helper modules under `TypeSound/Decs` total 1964 nonblank lines (about
3.9x), the excess being one case lemma per declaration constructor and helper
lemmas for type-definition map disjointness and `goodCtMap` union. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "decs_type_sound_no_check"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])
  (fmap_as_finite_support_existentials := [ctMapImpl, tenvSImpl])]
theorem decs_type_sound_no_check {σ : Type}
    (st : State σ) (env : SemEnv Value) (ds : List Dec) (st' : State σ)
    (r : Result (SemEnv Value) Value)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (tenv : TypeEnv)
    (tids : TypeIds) (tenv' : TypeEnv) :
    evaluateDecs st env ds = (st', r) ∧
      TypeDs false tenv ds tids tenv' ∧
      typeSoundInvariant st env ctMap tenvS tids tenv →
    ∃ (ctMapImpl : HolFiniteMapExact Stamp
        (List MlString × List SemanticT × TypeIdent)),
      ∃ (tenvSImpl : HolFiniteMapExact Nat StoreT),
      weakCT ctMapImpl ctMap ∧
      (range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
        entry.2.2) ctMapImpl) \
        range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
          entry.2.2) ctMap)) ⊆ (tids : Set Nat) ∧
      storeTypeExtension tenvS tenvSImpl ∧
      match r with
      | .val env' =>
        typeAllEnv ctMapImpl tenvSImpl env' tenv' ∧
        typeSoundInvariant st' (extendDecEnv env' env) ctMapImpl tenvSImpl
          (fun _ => False) (extendDecTenv tenv' tenv)
      | .err (.raise err_v) =>
        TypeV 0 ctMapImpl tenvSImpl err_v Texn ∧
        typeSoundInvariant st' env ctMapImpl tenvSImpl (fun _ => False) tenv
      | .err (.abort .typeError) => False
      | .err (.abort .timeoutError) => True
      | .err (.abort (.ffiError _)) => True := by
  intro h
  rcases h with ⟨hrun, htyped, hinv⟩
  let P0 : State σ → SemEnv Value → List AstHOL.Exp → Prop := fun _ _ _ => True
  let P1 : State σ → SemEnv Value → Value → List (Pat × AstHOL.Exp) → Value → Prop :=
    fun _ _ _ _ _ => True
  let P2 : State σ → SemEnv Value → List Dec → Prop := fun s e l => NoCheckSound s e l
  have hAll : (∀ s env es, P0 s env es) ∧
      (∀ s env value rows err, P1 s env value rows err) ∧
      (∀ s env ds, P2 s env ds) := by
    refine fullEvaluateInd P0 P1 P2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P0]
    · simp [P1]
    · simp [P1]
    · intro s env
      exact noCheck_nil s env
    · intro s env first second rest ih
      exact noCheck_cons s env first second rest ih.2 ih.1
    · intro s env loc pat expr ih
      exact noCheck_dlet s env loc pat expr
    · intro s env loc funs
      exact noCheck_dletrec s env loc funs
    · intro s env loc types
      exact noCheck_dtype s env loc types
    · intro s env loc vars name typ
      exact noCheck_dtabbrev s env loc vars name typ
    · intro s env name
      exact noCheck_denv s env name
    · intro s env loc name types
      exact noCheck_dexn s env loc name types
    · intro s env name decs ih
      exact noCheck_dmod s env name decs ih
    · intro s env localDecs decs ih
      exact noCheck_dlocal s env localDecs decs ih.2 ih.1
  obtain ⟨-, -, hDecs⟩ := hAll
  exact hDecs st env ds st' r ctMap tenvS tenv tids tenv' hrun htyped hinv

end Flapjack.TypeSound
