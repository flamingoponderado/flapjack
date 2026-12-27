module

public import Flapjack.TypeSound.Exp.Common
public import Flapjack.TypeSound.Exp.Simple
public import Flapjack.TypeSound.Exp.Seq
public import Flapjack.TypeSound.Exp.Control
public import Flapjack.TypeSound.Exp.Constructor
public import Flapjack.TypeSound.Exp.Letrec
public import Flapjack.TypeSound.Exp.Match
public import Flapjack.TypeSound.Exp.Handle
public import Flapjack.TypeSound.Exp.Mat
public import Flapjack.TypeSound.Exp.App

@[expose] public section

/-! Source expression and pattern-match-row type soundness, assembled by the
source evaluation induction. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- Canonical-map witness for `exp_type_sound`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_exp_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `exp_type_sound`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_exp_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `exp_type_sound`'s first extended store
typing. -/
theorem holFmapAsFiniteSupportExistentialWitness_exp_type_sound_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).lookup = tenvSImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).finiteSupport =
        tenvSImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl) = tenvSImpl := by
  cases tenvSImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map codec witness for `exp_type_sound`'s second extended store
typing. -/
theorem holFmapAsFiniteSupportExistentialWitness_exp_type_sound_tenvSImpl2
    (tenvSImpl2 : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl2)).lookup =
        tenvSImpl2.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl2)).finiteSupport =
        tenvSImpl2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl2) = tenvSImpl2 := by
  cases tenvSImpl2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `exp_type_sound` (`typeSoundScript.sml:1323`): source expression
and pattern-match-row evaluation preserve source typing. Both HOL existential
store typings are alpha-renamed `tenvSImpl` and `tenvSImpl2`. The constructor
map and store typing are shared by both conjuncts. Proof length: HOL's proof has 595 nonblank
lines, and the Lean proof and untagged helper modules in `TypeSound/Exp*.lean`
total 1692 nonblank lines (about 2.8x), the excess being one explicit case
lemma per source expression constructor and the pattern-match-row lemmas
replacing HOL's tactic automation. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "exp_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])
  (fmap_as_finite_support_existentials := [tenvSImpl, tenvSImpl2])]
theorem exp_type_sound {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    (∀ (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp)
      (r : Result (List Value) Value) (s' : State σ) (tenv : TypeEnv)
      (tenvE : TenvValExp) (ts : List SemanticT) (tvs : Nat)
      (tenvS : HolFiniteMapExact Nat StoreT),
      evaluate s env es = (s', r) ∧ tenvOk tenv ∧ tenvValExpOk tenvE ∧
        goodCtMap ctMap ∧ numTvs tenvE = 0 ∧
        typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
        typeS ctMap s.refs tenvS ∧
        (tvs ≠ 0 → es.all isValue = true) ∧
        TypeEs tenv (bindTvar tvs tenvE) es ts →
      ∃ (tenvSImpl : HolFiniteMapExact Nat StoreT),
        typeS ctMap s'.refs tenvSImpl ∧
        storeTypeExtension tenvS tenvSImpl ∧
        s'.nextTypeStamp = s.nextTypeStamp ∧
        s'.nextExnStamp = s.nextExnStamp ∧
        match r with
        | .val vs => List.Forall₂ (TypeV tvs ctMap tenvSImpl) vs ts
        | .err (.raise v) => TypeV 0 ctMap tenvSImpl v Texn
        | .err (.abort .timeoutError) => True
        | .err (.abort (.ffiError _)) => True
        | .err (.abort .typeError) => False) ∧
    (∀ (s : State σ) (env : SemEnv Value) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : Result (List Value) Value) (s' : State σ) (tenv : TypeEnv)
      (tenvE : TenvValExp) (t1 t2 : SemanticT) (tvs : Nat)
      (tenvS : HolFiniteMapExact Nat StoreT),
      evaluateMatch s env v pes err_v = (s', r) ∧ tenvOk tenv ∧
        tenvValExpOk tenvE ∧ goodCtMap ctMap ∧ numTvs tenvE = 0 ∧
        typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
        typeS ctMap s.refs tenvS ∧
        TypeV tvs ctMap tenvS v t1 ∧
        TypeV 0 ctMap tenvS err_v Texn ∧
        typePes tvs tvs tenv tenvE pes t1 t2 →
      ∃ (tenvSImpl2 : HolFiniteMapExact Nat StoreT),
        typeS ctMap s'.refs tenvSImpl2 ∧
        storeTypeExtension tenvS tenvSImpl2 ∧
        s'.nextTypeStamp = s.nextTypeStamp ∧
        s'.nextExnStamp = s.nextExnStamp ∧
        match r with
        | .val vs => TypeV tvs ctMap tenvSImpl2 (headValue vs) t2
        | .err (.raise v) => TypeV 0 ctMap tenvSImpl2 v Texn
        | .err (.abort .timeoutError) => True
        | .err (.abort (.ffiError _)) => True
        | .err (.abort .typeError) => False) := by
  let P0 : State σ → SemEnv Value → List AstHOL.Exp → Prop :=
    fun s env es => ExpSound ctMap s env es
  let P1 : State σ → SemEnv Value → Value → List (Pat × AstHOL.Exp) → Value → Prop :=
    fun s env value rows err => MatchSound ctMap s env value rows err
  let P2 : State σ → SemEnv Value → List Dec → Prop := fun _ _ _ => True
  have hAll : (∀ s env es, P0 s env es) ∧
      (∀ s env value rows err, P1 s env value rows err) ∧
      (∀ s env ds, P2 s env ds) := by
    refine fullEvaluateInd P0 P1 P2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s env
      exact expSound_nil ctMap s env
    · intro s env first second rest ih
      exact expSound_cons ctMap s env first second rest ih.1 ih.2
    · intro s env lit
      exact expSound_lit ctMap s env lit
    · intro s env expr ih
      exact expSound_raise ctMap s env expr ih
    · intro s env expr rows ih
      exact expSound_handle ctMap s env expr rows ih.1 ih.2
    · intro s env name args ih
      exact expSound_con ctMap s env name args ih
    · intro s env name
      exact expSound_var ctMap s env name
    · intro s env name body
      exact expSound_fn ctMap s env name body
    · intro s env op args ih
      exact expSound_app ctMap s env op args ih.1 ih.2.2.2
    · intro s env op first second ih
      exact expSound_log ctMap s env op first second ih.1 ih.2
    · intro s env cond yes no ih
      exact expSound_if ctMap s env cond yes no ih.1 ih.2
    · intro s env expr rows ih
      exact expSound_mat ctMap s env expr rows ih.1 ih.2
    · intro s env name bound body ih
      exact expSound_let ctMap s env name bound body ih.1 ih.2
    · intro s env funs body ih
      exact expSound_letrec ctMap s env funs body ih
    · intro s env expr typ ih
      exact expSound_tannot ctMap s env expr typ ih
    · intro s env expr loc ih
      exact expSound_lannot ctMap s env expr loc ih
    · intro s env value err
      exact matchSound_nil ctMap s env value err
    · intro s env value pat expr rows err ih
      exact matchSound_cons ctMap s env value pat expr rows err ih.1 ih.2
    · intro s env
      trivial
    · intro s env first second rest ih
      trivial
    · intro s env loc pat expr ih
      trivial
    · intro s env loc funs
      trivial
    · intro s env loc types
      trivial
    · intro s env loc vars name typ
      trivial
    · intro s env name
      trivial
    · intro s env loc name types
      trivial
    · intro s env name decs ih
      trivial
    · intro s env localDecs decs ih
      trivial
  obtain ⟨hExp, hMatch, -⟩ := hAll
  refine ⟨?_, ?_⟩
  · intro s env es r s' tenv tenvE ts tvs tenvS hprem
    exact hExp s env es r s' tenv tenvE ts tvs tenvS hprem
  · intro s env v pes err_v r s' tenv tenvE t1 t2 tvs tenvS hprem
    exact hMatch s env v pes err_v r s' tenv tenvE t1 t2 tvs tenvS hprem

end Flapjack.TypeSound
