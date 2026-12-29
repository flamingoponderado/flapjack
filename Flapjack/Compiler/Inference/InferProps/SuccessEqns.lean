module

public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.Compiler.Inference.InferProps.TypeDefinitionCheck
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Duplicates

@[expose] public section

/-! The full source success-equation conjunction for the inference monad. -/
namespace Flapjack.Compiler.Inference.InferProps.SuccessEqns
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.NamespaceHOL
  Flapjack.Translator.Monadic.MonadBase
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify

/-- Same-module relation witness for the `InferState.subst` field. -/
theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential-map witness for the constraint-success binders. -/
theorem holFmapAsFiniteSupportExistentialWitness_successEqns_s
    (s : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup = s.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `success_eqns`: the source inversion rules of the inference monad
as one conjunction, in the HOL declaration order. The inference constraint
models are equal to HOL's definitions for well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a choice.
In conjunct 14 (`apply_subst_list`), HOL leaves `ts st v st'` free at theorem
level; Lean quantifies them inside the conjunct, which is equivalent.
Length note: HOL is 14 lines (724-737); the Lean file totals 208 lines (14.9x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "success_eqns" 736
  (fmap_as_finite_support_relation := [InferState.subst])
  (fmap_as_finite_support_existentials := [s])]
theorem successEqns {α β γ δ ε : Type} :
    (∀ (v : α) (st : β) (v' : α) (st' : β),
      ret (state := β) (value := α) (exception := γ) v st =
          ((.success v' : Exc α γ), st') ↔
        v = v' ∧ st = st') ∧
    (∀ (f : M α β γ) (g : β → M α δ γ) (st st' : α) (v : δ),
      bind f g st = ((.success v : Exc δ γ), st') ↔
        ∃ (v' : β) (st'' : α),
          f st = ((.success v' : Exc β γ), st'') ∧
            g v' st'' = ((.success v : Exc δ γ), st')) ∧
    (∀ (f : M α β γ) (g : M α δ γ) (st st' : α) (v : δ),
      ignoreBind f g st = ((.success v : Exc δ γ), st') ↔
        ∃ (v' : β) (st'' : α),
          f st = ((.success v' : Exc β γ), st'') ∧
            g st'' = ((.success v : Exc δ γ), st')) ∧
    (∀ (st : InferState) (t : InferT) (st' : InferState),
      freshUvar (ε := α) st = ((.success t : Exc InferT α), st') ↔
        t = .uvar st.nextUvar ∧ st' = { st with nextUvar := st.nextUvar + 1 }) ∧
    (∀ (t1 : InferT) (st1 : InferState) (t2 : InferT) (st2 : InferState),
      applySubst (error := α) t1 st1 = ((.success t2 : Exc InferT α), st2) ↔
        st2 = st1 ∧ t2 = tWalkstar st1.subst t1) ∧
    (∀ (l : LocErrInfo) (t1 : InferT) (t2 : InferT) (st : InferState)
      (st' : InferState) (x : Unit),
      addConstraintModel l t1 t2 st =
          ((.success x : Exc Unit (Option Locs × MlString)), st') ↔
        x = () ∧ ∃ s : HolFiniteMapExact Nat InferT,
          tUnifyModel st.subst t1 t2 = some s ∧ st' = { st with subst := s }) ∧
    (∀ (loc : LocErrInfo) (x : Ident MlString MlString) (err : MlString)
      (l : Namespace MlString MlString α) (st : β) (v : α) (st' : β),
      lookupStEx loc err x l st =
          ((.success v : Exc α (Option Locs × MlString)), st') ↔
        nsLookup l x = some v ∧ st = st') ∧
    (∀ (n : Nat) (st : InferState) (ts : List InferT) (st' : InferState),
      freshUvars (ε := α) n st = ((.success ts : Exc (List InferT) α), st') ↔
        ts = (List.range n).map (fun k => InferT.uvar (st.nextUvar + k)) ∧
          st' = { st with nextUvar := st.nextUvar + n }) ∧
    (∀ (l : LocErrInfo) (m : α) (st : β) (v : γ) (st' : β),
      failwith (state := β) (value := γ) (error := α) l m st =
          ((.success v : Exc γ (Option Locs × α)), st') ↔ False) ∧
    (∀ (l : LocErrInfo) (ts1 ts2 : List InferT) (st st' : InferState) (x : Unit),
      addConstraintsModel l ts1 ts2 st =
          ((.success x : Exc Unit (Option Locs × MlString)), st') ↔
        ts1.length = ts2.length ∧ x = () ∧ st.nextUvar = st'.nextUvar ∧
          st.nextId = st'.nextId ∧
          pureAddConstraints st.subst (ts1.zip ts2) st'.subst) ∧
    (∀ (v : Unit), v = ()) ∧
    (∀ (l : LocErrInfo) (tenvT : TenvAbbrev) (tds : TypeDef) (s : α)
      (r : Unit) (s' : α),
      checkTypeDefinition l tenvT tds s =
          ((.success r : Exc Unit (Option Locs × MlString)), s') ↔
        s' = s ∧ checkCtorTenv tenvT tds) ∧
    (∀ (st : InferState) (v : Nat) (st' : InferState),
      getNextUvar (ε := α) st = ((.success v : Exc Nat α), st') ↔
        v = st.nextUvar ∧ st = st') ∧
    (∀ (ts : List InferT) (st : InferState) (v : List InferT) (st' : InferState),
      Flapjack.Compiler.Inference.Infer.Operations.applySubstList
          (error := α) ts st =
          ((.success v : Exc (List InferT) α), st') ↔
        bind (read (state := InferState) (error := α))
          (fun (st : InferState) =>
            ret (state := InferState) (exception := α)
              (ts.map (tWalkstar st.subst))) st =
          ((.success v : Exc (List InferT) α), st')) ∧
    (∀ (P : Bool) (l : LocErrInfo) (m : α) (st : β) (v : Unit) (st' : β),
      guard (state := β) (error := α) P l m st =
          ((.success v : Exc Unit (Option Locs × α)), st') ↔
        P ∧ v = () ∧ st = st') ∧
    ((read (state := α) (error := β) : M α α β) =
      fun (s : α) => ((.success s : Exc α β), s)) ∧
    (∀ (opt : Option α) (f : β → Exc γ δ × ε) (g : α → β → Exc γ δ × ε)
      (v : γ) (st : β) (st' : ε),
      (match opt with | none => f | some x => g x) st =
          ((.success v : Exc γ δ), st') ↔
        (opt = none ∧ f st = ((.success v : Exc γ δ), st')) ∨
          (∃ x : α, opt = some x ∧
            g x st = ((.success v : Exc γ δ), st'))) ∧
    (∀ (l : LocErrInfo) (f : α → β) (ls : List α) (s : γ) (r : Unit)
      (s' : γ),
      checkDups (state := γ) l f ls s =
          ((.success r : Exc Unit (Option Locs × β)), s') ↔
        s' = s ∧ ls.Nodup) ∧
    ((∀ (t : AstT) (l : LocErrInfo) (f : MlString → MlString)
        (tenvT : TenvAbbrev) (fvs : List MlString) (r : SemanticT)
        (s s' : α),
        typeNameCheckSubst l f tenvT fvs t s =
            ((.success r : Exc SemanticT (Option Locs × MlString)), s') ↔
          s = s' ∧ r = typeNameSubst tenvT t ∧
            checkFreevarsAst fvs t = true ∧ checkTypeNames tenvT t = true) ∧
      (∀ (ts : List AstT) (l : LocErrInfo) (f : MlString → MlString)
        (tenvT : TenvAbbrev) (fvs : List MlString) (r : List SemanticT)
        (s s' : α),
        typeNameCheckSubstList l f tenvT fvs ts s =
            ((.success r : Exc (List SemanticT) (Option Locs × MlString)), s') ↔
          s = s' ∧ r = ts.map (typeNameSubst tenvT) ∧
            checkFreevarsAstList fvs ts = true ∧
              checkTypeNamesList tenvT ts = true)) ∧
    (∀ (l : LocErrInfo) (tenvT : TenvAbbrev) (tvs : List MlString)
      (ts : List (MlString × List AstT)) (s s' : α),
      checkCtorTypes l tenvT tvs ts s =
          ((.success () : Exc Unit (Option Locs × MlString)), s') ↔
        s = s' ∧ ∀ ctor ∈ ts,
          checkFreevarsAstList tvs ctor.2 = true ∧
            checkTypeNamesList tenvT ctor.2 = true) ∧
    (∀ (l : LocErrInfo) (tenvT : TenvAbbrev) (tds : TypeDef) (s s' : α),
      (tds.map (fun d => d.2.1)).Nodup →
        (checkCtors l tenvT tds s =
            ((.success () : Exc Unit (Option Locs × MlString)), s') ↔
          s' = s ∧ checkCtorTenv tenvT tds)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v st v' st'
    exact retSuccess v st v' st'
  · intro f g st st' v
    exact bindSuccess f g st v st'
  · intro f g st st' v
    exact ignoreBindSuccess f g st v st'
  · intro st t st'
    exact freshUvarSuccess (ε := α) st t st'
  · intro t1 st1 t2 st2
    exact applySubstSuccess (error := α) t1 st1 t2 st2
  · intro l t1 t2 st st' x
    exact addConstraintSuccess l t1 t2 st st' x
  · intro loc x err l st v st'
    exact lookupStExSuccess loc err x l st v st'
  · intro n st ts st'
    exact nFreshUvarSuccess (ε := α) n st ts st'
  · intro l m st v st'
    exact failwithSuccess (state := β) (value := γ) (error := α) l m st v st'
  · intro l ts1 ts2 st st' x
    exact addConstraintsSuccess l ts1 ts2 st st' x
  · intro v
    cases v
    rfl
  · intro l tenvT tds s r s'
    exact checkTypeDefinitionSuccess (σ := α) l tenvT tds s r s'
  · intro st v st'
    exact getNextUvarSuccess (ε := α) st v st'
  · intro ts st v st'
    simp [Flapjack.Compiler.Inference.Infer.Operations.applySubstList]
  · intro P l m st v st'
    exact guardSuccess (state := β) (error := α) P l m st v st'
  · rfl
  · intro opt f g v st st'
    cases opt with
    | none => simp
    | some x => simp
  · intro l f ls s r s'
    exact checkDups_success (state := γ) (error := β) l f ls s r s'
  · exact typeNameCheckSubstSuccess (σ := α)
  · intro l tenvT tvs ts s s'
    exact checkCtorTypesSuccess (σ := α) l tenvT tvs ts s s'
  · intro l tenvT tds s s' hprem
    exact checkCtorsSuccess (σ := α) l tenvT tds s s' hprem

end Flapjack.Compiler.Inference.InferProps.SuccessEqns
