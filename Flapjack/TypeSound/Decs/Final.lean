module

public import Flapjack.TypeSound.Decs.Sound
public import Flapjack.TypeSysProps.DeclTyping
public import Flapjack.SemanticsHOL

@[expose] public section

/-! Final source declaration and program type soundness theorems. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps Flapjack.SemanticsHOL

/-- Canonical-map witness for `decs_type_sound`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_decs_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `decs_type_sound`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_decs_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `decs_type_sound`'s extended constructor map. -/
theorem holFmapAsFiniteSupportExistentialWitness_decs_type_sound_ctMapImpl
    (ctMapImpl : HolFiniteMapExact Stamp
      (List MlString × List SemanticT × TypeIdent)) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMapImpl)).lookup = ctMapImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMapImpl)).finiteSupport =
        ctMapImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMapImpl) = ctMapImpl := by
  cases ctMapImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map codec witness for `decs_type_sound`'s extended store typing. -/
theorem holFmapAsFiniteSupportExistentialWitness_decs_type_sound_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).lookup = tenvSImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).finiteSupport =
        tenvSImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl) = tenvSImpl := by
  cases tenvSImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Original `decs_type_sound` (`typeSoundScript.sml:2629`): source
declaration-list evaluation under either uniqueness setting preserves source
typing. The HOL existentials are alpha-renamed `ctMapImpl` and `tenvSImpl`.
Proof length: HOL's proof has 7 nonblank lines; this port is 16 nonblank lines
(about 2.3x), the excess being the delegation through `type_d_check_uniq` and
`decs_type_sound_no_check`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "decs_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])
  (fmap_as_finite_support_existentials := [ctMapImpl, tenvSImpl])]
theorem decs_type_sound {σ : Type}
    (st : State σ) (env : SemEnv Value) (ds : List Dec) (extra_checks : Bool)
    (st' : State σ) (r : Result (SemEnv Value) Value)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (tenv : TypeEnv)
    (tids : TypeIds) (tenv' : TypeEnv) :
    evaluateDecs st env ds = (st', r) ∧
      TypeDs extra_checks tenv ds tids tenv' ∧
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
  have hno : TypeDs false tenv ds tids tenv' :=
    typeDCheckUniq.2 extra_checks tenv ds tids tenv' htyped
  exact decs_type_sound_no_check st env ds st' r ctMap tenvS tenv tids tenv'
    ⟨hrun, hno, hinv⟩

/-- Canonical-map witness for `semantics_type_sound`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_semantics_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `semantics_type_sound`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_semantics_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `semantics_type_sound` (`typeSoundScript.sml:2660`): a well-typed
source program never produces the failure behaviour. The two map binders of the
type-soundness invariant use the canonical finite-support carrier. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "semantics_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem semantics_type_sound {σ : Type}
    (st : State σ) (env : SemEnv Value) (tops : List Dec)
    (r : HolBehaviour) (checks : Bool)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (tenv : TypeEnv)
    (new_tenv : TypeEnv) (tids : TypeIds) :
    semanticsProg st env tops r ∧
      TypeDs checks tenv tops tids new_tenv ∧
      typeSoundInvariant st env ctMap tenvS tids tenv →
    r ≠ .fail := by
  intro h
  rcases h with ⟨hsem, htyped, hinv⟩
  intro hfail
  subst r
  simp only [semanticsProg] at hsem
  obtain ⟨clock, hclock⟩ := hsem
  unfold evaluateProgWithClock at hclock
  cases hEval : evaluateDecs { st with clock := clock } env tops with
  | mk next result =>
    rw [hEval] at hclock
    dsimp only at hclock
    have hresult : result = .err (.abort .typeError) := hclock
    subst result
    have hinvK : typeSoundInvariant { st with clock := clock } env ctMap tenvS
        tids tenv := hinv
    obtain ⟨_, _, _, _, _, hfalse⟩ :=
      decs_type_sound { st with clock := clock } env tops checks next
        (.err (.abort .typeError)) ctMap tenvS tenv tids new_tenv
        ⟨hEval, htyped, hinvK⟩
    simp at hfalse

end Flapjack.TypeSound
