module

public import Flapjack.Compiler.Inference.Infer.TypeNameCheckState

@[expose] public section

/-! State preservation for source type-name checking. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.Translator.Monadic.MonadBase Flapjack.NamespaceHOL
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.TypeNameCheck

/-- Both type-name checkers preserve their input state, including on errors. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "type_name_check_subst_state"]
theorem typeNameCheckSubstState {σ : Type} :
    (∀ (t : AstT) (l : LocErrInfo) (err : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (s : σ) (r : Exc SemanticT (Option Locs × MlString)) (s' : σ),
      typeNameCheckSubst l err env fvs t s = (r, s') → s = s') ∧
    (∀ (ts : List AstT) (l : LocErrInfo) (err : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (s : σ) (r : Exc (List SemanticT) (Option Locs × MlString)) (s' : σ),
      typeNameCheckSubstList l err env fvs ts s = (r, s') → s = s') := by
  constructor
  · intro t l err env fvs s r s' run
    have result := congrArg Prod.snd run
    rw [typeNameCheckPreservesState l err env fvs t s] at result
    exact result
  · intro ts l err env fvs s r s' run
    have result := congrArg Prod.snd run
    rw [typeNameChecksPreserveState l err env fvs ts s] at result
    exact result

/-- The mutual source-type substitution list is the mapped singleton substitution. -/
private theorem typeNameSubstListEqMap (env : TenvAbbrev) (ts : List AstT) :
    typeNameSubstList env ts = ts.map (typeNameSubst env) := by
  induction ts with
  | nil => simp [typeNameSubstList]
  | cons t ts ih => simp [typeNameSubstList, ih]

/-- Original `type_name_check_subst_success` (`inferPropsScript.sml:590`): the
    type-name checker succeeds exactly when the state is unchanged, the result
    is the named substitution of the source type, and both source checks pass.

    Q27: this proof is about 7x HOL's 25-line script, which drives the same
    statement through `Induct` and `every_case_tac`; here the mutual recursion
    over `AstT` and `AstT list` is replayed through `AstT.rec` with a list
    motive, and each monadic step is decomposed through the tagged success
    laws before the `nsLookup` split. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "type_name_check_subst_success"]
theorem typeNameCheckSubstSuccess {σ : Type} :
    (∀ (t : AstT) (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (r : SemanticT) (s s' : σ),
      typeNameCheckSubst l f env fvs t s =
          ((.success r : Exc SemanticT (Option Locs × MlString)), s') ↔
        s = s' ∧ r = typeNameSubst env t ∧ checkFreevarsAst fvs t = true ∧
          checkTypeNames env t = true) ∧
    (∀ (ts : List AstT) (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (r : List SemanticT) (s s' : σ),
      typeNameCheckSubstList l f env fvs ts s =
          ((.success r : Exc (List SemanticT) (Option Locs × MlString)), s') ↔
        s = s' ∧ r = ts.map (typeNameSubst env) ∧ checkFreevarsAstList fvs ts = true ∧
          checkTypeNamesList env ts = true) := by
  have hType : ∀ (t : AstT) (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (r : SemanticT) (s s' : σ),
      typeNameCheckSubst l f env fvs t s =
          ((.success r : Exc SemanticT (Option Locs × MlString)), s') ↔
        s = s' ∧ r = typeNameSubst env t ∧ checkFreevarsAst fvs t = true ∧
          checkTypeNames env t = true := by
    intro t
    refine AstT.rec
      (motive_1 := fun t => ∀ (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
        (fvs : List MlString) (r : SemanticT) (s s' : σ),
        typeNameCheckSubst l f env fvs t s =
            ((.success r : Exc SemanticT (Option Locs × MlString)), s') ↔
          s = s' ∧ r = typeNameSubst env t ∧ checkFreevarsAst fvs t = true ∧
            checkTypeNames env t = true)
      (motive_2 := fun ts => ∀ (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
        (fvs : List MlString) (r : List SemanticT) (s s' : σ),
        typeNameCheckSubstList l f env fvs ts s =
            ((.success r : Exc (List SemanticT) (Option Locs × MlString)), s') ↔
          s = s' ∧ r = ts.map (typeNameSubst env) ∧ checkFreevarsAstList fvs ts = true ∧
            checkTypeNamesList env ts = true)
      ?_ ?_ ?_ ?_ ?_ ?_ t
    · intro tv l f env fvs r s s'
      have hcf : (fvs.contains tv = true) ↔ (decide (tv ∈ fvs) = true) := by
        simp [decide_eq_true_eq]
      simp only [typeNameCheckSubst, typeNameSubst, checkFreevarsAst, checkTypeNames]
      simp only [ignoreBindSuccess, guardSuccess, retSuccess]
      constructor
      · rintro ⟨v', st'', ⟨hp, -, hs⟩, hr, hs'⟩
        exact ⟨hs.trans hs', hr.symm, hcf.mpr hp, trivial⟩
      · rintro ⟨hs, hr, hc, -⟩
        exact ⟨(), s, ⟨hcf.mp hc, trivial, rfl⟩, hr.symm, hs⟩
    · intro a b iha ihb l f env fvs r s s'
      simp only [typeNameCheckSubst, typeNameSubst, checkFreevarsAst, checkTypeNames]
      simp only [bindSuccess, retSuccess]
      constructor
      · rintro ⟨a', st1, ha, b', st2, hb, hr, hs2⟩
        obtain ⟨h1, h2, h3, h4⟩ := (iha l f env fvs a' s st1).mp ha
        obtain ⟨h5, h6, h7, h8⟩ := (ihb l f env fvs b' st1 st2).mp hb
        refine ⟨h1.trans (h5.trans hs2), ?_, ?_, ?_⟩
        · exact hr.symm.trans (by rw [h2, h6])
        · simp only [Bool.and_eq_true]
          exact ⟨h3, h7⟩
        · simp only [Bool.and_eq_true]
          exact ⟨h4, h8⟩
      · rintro ⟨hs, hr, hc, ht⟩
        simp only [Bool.and_eq_true] at hc ht
        refine ⟨typeNameSubst env a, s,
          (iha l f env fvs (typeNameSubst env a) s s).mpr ⟨rfl, rfl, hc.1, ht.1⟩,
          typeNameSubst env b, s,
          (ihb l f env fvs (typeNameSubst env b) s s).mpr ⟨rfl, rfl, hc.2, ht.2⟩,
          hr.symm, hs⟩
    · intro ts ih l f env fvs r s s'
      have hmap := typeNameSubstListEqMap env ts
      simp only [typeNameCheckSubst, typeNameSubst, checkFreevarsAst, checkTypeNames]
      simp only [bindSuccess, retSuccess]
      constructor
      · rintro ⟨ts', st, hlist, hr, hs⟩
        obtain ⟨h1, h2, h3, h4⟩ := (ih l f env fvs ts' s st).mp hlist
        refine ⟨h1.trans hs, ?_, h3, h4⟩
        exact hr.symm.trans (by rw [h2, ← hmap])
      · rintro ⟨hs, hr, hc, ht⟩
        refine ⟨ts.map (typeNameSubst env), s,
          (ih l f env fvs (ts.map (typeNameSubst env)) s s).mpr ⟨rfl, rfl, hc, ht⟩,
          ?_, hs⟩
        rw [hr, ← hmap]
    · intro ts tc ih l f env fvs r s s'
      have hmap := typeNameSubstListEqMap env ts
      simp only [typeNameCheckSubst, typeNameSubst, checkFreevarsAst, checkTypeNames]
      simp only [bindSuccess, lookupStExSuccess, ignoreBindSuccess, guardSuccess, retSuccess,
        decide_eq_true_eq]
      cases hlook : nsLookup env tc with
      | none =>
        simp only [hlook] at *
        simp
      | some pair =>
        obtain ⟨tvs, body⟩ := pair
        simp only [hlook] at *
        constructor
        · rintro ⟨ts', st1, hlist, p, st2, hlk, v', st3, hg, hr, hs3⟩
          obtain ⟨h1, h2, h3, h4⟩ := (ih l f env fvs ts' s st1).mp hlist
          have hp : p = (tvs, body) := by simpa using hlk.1.symm
          subst hp
          obtain ⟨hg1, -, hs2⟩ := hg
          refine ⟨h1.trans (hlk.2.trans (hs2.trans hs3)), ?_, h3, ?_⟩
          · exact hr.symm.trans (by rw [h2, ← hmap])
          · simp only [Bool.and_eq_true]
            exact ⟨by simpa using hg1, h4⟩
        · rintro ⟨hs, hr, hc, ht⟩
          simp only [Bool.and_eq_true] at ht
          refine ⟨ts.map (typeNameSubst env), s,
            (ih l f env fvs (ts.map (typeNameSubst env)) s s).mpr ⟨rfl, rfl, hc, ht.2⟩,
            (tvs, body), s, ⟨rfl, rfl⟩, (), s, ⟨by simpa using ht.1, trivial, rfl⟩, ?_, hs⟩
          rw [hr, ← hmap]
    · intro l f env fvs r s s'
      simp only [typeNameCheckSubstList, checkFreevarsAstList, checkTypeNamesList, retSuccess]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, trivial, trivial⟩
      · rintro ⟨rfl, rfl, -, -⟩
        exact ⟨rfl, rfl⟩
    · intro head tail hh ht l f env fvs r s s'
      simp only [typeNameCheckSubstList, checkFreevarsAstList, checkTypeNamesList]
      simp only [bindSuccess, retSuccess]
      constructor
      · rintro ⟨h', st1, hhead, ts', st2, htail, hr, hs⟩
        obtain ⟨h1, h2, h3, h4⟩ := (hh l f env fvs h' s st1).mp hhead
        obtain ⟨h5, h6, h7, h8⟩ := (ht l f env fvs ts' st1 st2).mp htail
        refine ⟨h1.trans (h5.trans hs), ?_, ?_, ?_⟩
        · exact hr.symm.trans (by rw [h2, h6, List.map_cons])
        · simp only [Bool.and_eq_true]
          exact ⟨h3, h7⟩
        · simp only [Bool.and_eq_true]
          exact ⟨h4, h8⟩
      · rintro ⟨hs, hr, hc, ht'⟩
        simp only [Bool.and_eq_true] at hc ht'
        refine ⟨typeNameSubst env head, s,
          (hh l f env fvs (typeNameSubst env head) s s).mpr ⟨rfl, rfl, hc.1, ht'.1⟩,
          tail.map (typeNameSubst env), s,
          (ht l f env fvs (tail.map (typeNameSubst env)) s s).mpr ⟨rfl, rfl, hc.2, ht'.2⟩,
          ?_, hs⟩
        rw [hr, List.map_cons]
  have hList : ∀ (ts : List AstT) (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (r : List SemanticT) (s s' : σ),
      typeNameCheckSubstList l f env fvs ts s =
          ((.success r : Exc (List SemanticT) (Option Locs × MlString)), s') ↔
        s = s' ∧ r = ts.map (typeNameSubst env) ∧ checkFreevarsAstList fvs ts = true ∧
          checkTypeNamesList env ts = true := by
    intro ts
    induction ts with
    | nil =>
      intro l f env fvs r s s'
      simp only [typeNameCheckSubstList, checkFreevarsAstList, checkTypeNamesList, retSuccess]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, trivial, trivial⟩
      · rintro ⟨rfl, rfl, -, -⟩
        exact ⟨rfl, rfl⟩
    | cons a as ih =>
      intro l f env fvs r s s'
      simp only [typeNameCheckSubstList, checkFreevarsAstList, checkTypeNamesList]
      simp only [bindSuccess, retSuccess]
      constructor
      · rintro ⟨a', st1, ha, ts', st2, htail, hr, hs⟩
        obtain ⟨h1, h2, h3, h4⟩ := (hType a l f env fvs a' s st1).mp ha
        obtain ⟨h5, h6, h7, h8⟩ := (ih l f env fvs ts' st1 st2).mp htail
        refine ⟨h1.trans (h5.trans hs), ?_, ?_, ?_⟩
        · exact hr.symm.trans (by rw [h2, h6, List.map_cons])
        · simp only [Bool.and_eq_true]
          exact ⟨h3, h7⟩
        · simp only [Bool.and_eq_true]
          exact ⟨h4, h8⟩
      · rintro ⟨hs, hr, hc, ht'⟩
        simp only [Bool.and_eq_true] at hc ht'
        refine ⟨typeNameSubst env a, s,
          (hType a l f env fvs (typeNameSubst env a) s s).mpr ⟨rfl, rfl, hc.1, ht'.1⟩,
          as.map (typeNameSubst env), s,
          (ih l f env fvs (as.map (typeNameSubst env)) s s).mpr ⟨rfl, rfl, hc.2, ht'.2⟩,
          ?_, hs⟩
        rw [hr, List.map_cons]
  exact ⟨hType, hList⟩

/-- `check_freevars_ast_list` as a per-element condition. -/
theorem checkFreevarsAstListEvery (fvs : List MlString) (ts : List AstT) :
    checkFreevarsAstList fvs ts = true ↔
      ∀ t ∈ ts, checkFreevarsAst fvs t = true := by
  induction ts with
  | nil => simp [checkFreevarsAstList]
  | cons t rest ih =>
    simp [checkFreevarsAstList, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]

/-- `check_type_names_list` as a per-element condition. -/
theorem checkTypeNamesListEvery (env : TenvAbbrev) (ts : List AstT) :
    checkTypeNamesList env ts = true ↔ ∀ t ∈ ts, checkTypeNames env t = true := by
  induction ts with
  | nil => simp [checkTypeNamesList]
  | cons t rest ih =>
    simp [checkTypeNamesList, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]

/-- Original `type_name_check_subst_thm` (`inferPropsScript.sml:1537`): a
    successful type-name check implies both source checks and returns the named
    substitution of the source type. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "type_name_check_subst_thm"]
theorem typeNameCheckSubstThm {σ : Type} :
    (∀ (t : AstT) (l : LocErrInfo) (err : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (st : σ) (r : SemanticT) (st' : σ),
      typeNameCheckSubst l err env fvs t st =
          ((.success r : Exc SemanticT (Option Locs × MlString)), st') →
        checkFreevarsAst fvs t = true ∧ checkTypeNames env t = true ∧
          r = typeNameSubst env t) ∧
    (∀ (ts : List AstT) (l : LocErrInfo) (err : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (st : σ) (rs : List SemanticT) (st' : σ),
      typeNameCheckSubstList l err env fvs ts st =
          ((.success rs : Exc (List SemanticT) (Option Locs × MlString)), st') →
        (∀ t ∈ ts, checkFreevarsAst fvs t = true) ∧
          (∀ t ∈ ts, checkTypeNames env t = true) ∧
            rs = ts.map (typeNameSubst env)) := by
  constructor
  · intro t l err env fvs st r st' h
    obtain ⟨-, hr, hfv, htn⟩ := (typeNameCheckSubstSuccess.1 t l err env fvs r st st').mp h
    exact ⟨hfv, htn, hr⟩
  · intro ts l err env fvs st rs st' h
    obtain ⟨-, hr, hfv, htn⟩ := (typeNameCheckSubstSuccess.2 ts l err env fvs rs st st').mp h
    exact ⟨(checkFreevarsAstListEvery fvs ts).1 hfv,
      (checkTypeNamesListEvery env ts).1 htn, hr⟩

set_option linter.unusedVariables false in
/-- Original `type_name_check_subst_comp_thm` (`inferPropsScript.sml:1557`): when
    both source checks pass the type-name checker succeeds with the named
    substitution and leaves the state unchanged. The vacuous HOL binders `r`,
    `rs` and `st'` are retained with their own type variables `β`, `γ` and `δ`. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "type_name_check_subst_comp_thm"]
theorem typeNameCheckSubstCompThm {σ β γ δ : Type} :
    (∀ (t : AstT) (l : LocErrInfo) (err : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (st : σ) (r : β),
      checkFreevarsAst fvs t = true ∧ checkTypeNames env t = true →
        typeNameCheckSubst l err env fvs t st =
          ((.success (typeNameSubst env t) : Exc SemanticT (Option Locs × MlString)), st)) ∧
    (∀ (ts : List AstT) (l : LocErrInfo) (err : MlString → MlString) (env : TenvAbbrev)
      (fvs : List MlString) (st : σ) (rs : γ) (st' : δ),
      (∀ t ∈ ts, checkFreevarsAst fvs t = true) ∧
          (∀ t ∈ ts, checkTypeNames env t = true) →
        typeNameCheckSubstList l err env fvs ts st =
          ((.success (ts.map (typeNameSubst env)) :
            Exc (List SemanticT) (Option Locs × MlString)), st)) := by
  constructor
  · intro t l err env fvs st r ⟨hfv, htn⟩
    exact (typeNameCheckSubstSuccess.1 t l err env fvs (typeNameSubst env t) st st).mpr
      ⟨rfl, rfl, hfv, htn⟩
  · intro ts l err env fvs st rs st' ⟨hfv, htn⟩
    exact (typeNameCheckSubstSuccess.2 ts l err env fvs (ts.map (typeNameSubst env)) st st).mpr
      ⟨rfl, rfl, (checkFreevarsAstListEvery fvs ts).2 hfv,
        (checkTypeNamesListEvery env ts).2 htn⟩

end Flapjack.Compiler.Inference.InferProps
