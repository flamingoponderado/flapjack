module

public import Flapjack.Compiler.Inference.Infer.Duplicates
public import Flapjack.Compiler.Inference.Infer.TypeDefinitions
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.TypeSysProps.Constructor

@[expose] public section

/-! Success laws for the source type-definition checks. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.Translator.Monadic.MonadBase Flapjack.NamespaceHOL
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.SemanticPrimitivesHOL
  Flapjack.TypeSysProps

/-- Original `check_ctor_types_success` (`inferPropsScript.sml:617`): checking
    the constructor argument types succeeds exactly when the state is unchanged
    and every constructor's argument list passes both source checks.

    Q27: this proof is about 4x HOL's 10-line script, which uses
    `every_case_tac` and the type-name success law directly; here the list
    induction and the `ignoreBind` decomposition are explicit. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_ctor_types_success"]
theorem checkCtorTypesSuccess {σ : Type} (l : LocErrInfo) (env : TenvAbbrev) (tvs : List MlString)
    (ts : List (MlString × List AstT)) (s s' : σ) :
    checkCtorTypes l env tvs ts s = ((.success () : Exc Unit (Option Locs × MlString)), s') ↔
      s = s' ∧ ∀ ctor ∈ ts,
        checkFreevarsAstList tvs ctor.2 = true ∧ checkTypeNamesList env ctor.2 = true := by
  induction ts generalizing l env tvs s s' with
  | nil =>
    simp [checkCtorTypes, retSuccess]
  | cons ctor ctors ih =>
    obtain ⟨name, argts⟩ := ctor
    simp only [checkCtorTypes, ignoreBindSuccess]
    constructor
    · rintro ⟨v', st'', hlist, hrest⟩
      obtain ⟨h1, h2, h3, h4⟩ :=
        (typeNameCheckSubstSuccess.2 argts l
          (fun tv => MlString.concat [ofString "Unbound type variable ", tv,
            ofString " in type definition with constructor ", name]) env tvs v' s st'').mp hlist
      obtain ⟨h5, h6⟩ := (ih l env tvs st'' s').mp hrest
      refine ⟨h1.trans h5, ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨h3, h4⟩
      · exact h6 c hc
    · rintro ⟨hs, hall⟩
      have hhead := hall (name, argts) (by simp)
      have htail : ∀ c ∈ ctors,
          checkFreevarsAstList tvs c.2 = true ∧ checkTypeNamesList env c.2 = true :=
        fun c hc => hall c (by simp [hc])
      exact ⟨argts.map (typeNameSubst env), s,
        (typeNameCheckSubstSuccess.2 argts l _ env tvs _ s s).mpr ⟨rfl, rfl, hhead.1, hhead.2⟩,
        (ih l env tvs s s').mpr ⟨hs, htail⟩⟩

/-- `check_freevars_ast_list` as a per-element condition. -/
private theorem checkFreevarsAstListEvery (tvs : List MlString) (ts : List AstT) :
    checkFreevarsAstList tvs ts = true ↔ ∀ t ∈ ts, checkFreevarsAst tvs t = true := by
  induction ts with
  | nil => simp [checkFreevarsAstList]
  | cons t rest ih =>
    simp [checkFreevarsAstList, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]

/-- `check_type_names_list` as a per-element condition. -/
private theorem checkTypeNamesListEvery (env : TenvAbbrev) (ts : List AstT) :
    checkTypeNamesList env ts = true ↔ ∀ t ∈ ts, checkTypeNames env t = true := by
  induction ts with
  | nil => simp [checkTypeNamesList]
  | cons t rest ih =>
    simp [checkTypeNamesList, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]

/-- The type-name projection used by `check_type_definition`, in the
    `Prod.snd.fst` form used by the `check_ctors_success` premise. -/
private theorem typeDefNamesMap (defs : TypeDef) :
    defs.map (fun (_, n, _) => n) = defs.map (fun d => d.2.1) := by
  induction defs with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨tvs, name, ctors⟩ := d
    simp [ih]

/-- `check_ctor_tenv` in per-definition form, under the `check_ctors_success`
    premise that the type names are distinct. HOL's `check_ctors` only checks
    the per-definition conjuncts; the extra `~MEM tn` conjunct of
    `check_ctor_tenv` is supplied by the premise. -/
theorem checkCtorTenvFlat (env : TenvAbbrev) (tds : TypeDef)
    (hprem : (tds.map (fun d => d.2.1)).Nodup) :
    checkCtorTenv env tds ↔
      ∀ d ∈ tds, (d.2.2.map Prod.fst).Nodup ∧ d.1.Nodup ∧
        ∀ ctor ∈ d.2.2, ∀ t ∈ ctor.2,
          checkFreevarsAst d.1 t = true ∧ checkTypeNames env t = true := by
  have hdc : ∀ d : List MlString × MlString × List (MlString × List AstT),
      checkDupCtors d = true ↔ (d.2.2.map Prod.fst).Nodup := by
    rintro ⟨tvs, name, ctors⟩
    rw [show checkDupCtors (tvs, name, ctors) = decide (ctors.map Prod.fst).Nodup from rfl]
    simp [decide_eq_true_eq]
  rw [checkCtorTenvEvery]
  constructor
  · rintro ⟨h1, h2, h3, -⟩ d hd
    exact ⟨(hdc d).1 (h1 d hd), h2 d hd, h3 d hd⟩
  · rintro h
    exact ⟨fun d hd => (hdc d).2 (h d hd).1, fun d hd => (h d hd).2.1,
      fun d hd ctor hc t ht => (h d hd).2.2 ctor hc t ht, hprem⟩

/-- Original `check_ctors_success` (`inferPropsScript.sml:651`): the constructor
    and type-parameter checks succeed exactly when the state is unchanged and
    every definition passes the constructor-tenant checks. The distinctness of
    the type names themselves, which HOL's `check_ctor_tenv` also records, is
    the premise.

    Q27: this proof is about 5x HOL's 9-line script, which inducts on the
    definition list and chains `every_case_tac` with the duplicate and
    constructor-type success laws; here the list induction, the `ignoreBind`
    decomposition and the `check_ctor_tenv` flattening are explicit. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_ctors_success"]
theorem checkCtorsSuccess {σ : Type} (l : LocErrInfo) (env : TenvAbbrev)
    (defs : TypeDef) (s s' : σ)
    (hpremise : (defs.map (fun d => d.2.1)).Nodup) :
    checkCtors l env defs s = ((.success () : Exc Unit (Option Locs × MlString)), s') ↔
      s' = s ∧ checkCtorTenv env defs := by
  rw [checkCtorTenvFlat env defs hpremise]
  induction defs generalizing env s s' with
  | nil =>
    simp [checkCtors, retSuccess]
    exact eq_comm
  | cons d rest ih =>
    obtain ⟨tvs, name, ctors⟩ := d
    simp only [List.map_cons, List.nodup_cons] at hpremise
    obtain ⟨-, hprem⟩ := hpremise
    simp only [checkCtors, ignoreBindSuccess, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨v1, s1, h1, v2, s2, h2, v3, s3, h3, h4⟩
      rw [checkDupsExec_success] at h1 h2
      rw [checkCtorTypesSuccess] at h3
      rw [ih env s3 s' hprem] at h4
      obtain ⟨h1a, hd1⟩ := h1
      obtain ⟨h2a, hd2⟩ := h2
      obtain ⟨h3a, hd3⟩ := h3
      obtain ⟨h4a, hd4⟩ := h4
      refine ⟨?_, ⟨hd1, hd2, ?_⟩, hd4⟩
      · exact h4a.trans (h3a.symm.trans (h2a.trans h1a))
      · intro ctor hc t ht
        exact ⟨(checkFreevarsAstListEvery tvs ctor.2).1 (hd3 ctor hc).1 t ht,
          (checkTypeNamesListEvery env ctor.2).1 (hd3 ctor hc).2 t ht⟩
    · rintro ⟨hss, ⟨hd1, hd2, hd3⟩, hrest⟩
      refine ⟨(), s, ?_, (), s, ?_, (), s, ?_, ?_⟩
      · rw [checkDupsExec_success]
        exact ⟨rfl, hd1⟩
      · rw [checkDupsExec_success]
        exact ⟨rfl, hd2⟩
      · rw [checkCtorTypesSuccess]
        refine ⟨rfl, ?_⟩
        intro ctor hc
        exact ⟨(checkFreevarsAstListEvery tvs ctor.2).2
            (fun t ht => (hd3 ctor hc t ht).1),
          (checkTypeNamesListEvery env ctor.2).2
            (fun t ht => (hd3 ctor hc t ht).2)⟩
      · rw [ih env s s' hprem]
        exact ⟨hss, hrest⟩

/-- Original `check_type_definition_success` (`inferPropsScript.sml:693`): the
    type-definition check succeeds exactly when the state is unchanged and
    every definition passes the constructor-tenant checks. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_type_definition_success"]
theorem checkTypeDefinitionSuccess {σ : Type} (l : LocErrInfo) (env : TenvAbbrev)
    (defs : TypeDef) (s : σ) (r : Unit) (s' : σ) :
    checkTypeDefinition l env defs s = ((.success r : Exc Unit (Option Locs × MlString)), s') ↔
      s' = s ∧ checkCtorTenv env defs := by
  simp only [checkTypeDefinition, ignoreBindSuccess]
  constructor
  · rintro ⟨v, s1, h1, h2⟩
    rw [checkDupsExec_success] at h1
    obtain ⟨h1a, hd⟩ := h1
    have hprem : (defs.map (fun d => d.2.1)).Nodup := by
      rw [← typeDefNamesMap defs]
      exact hd
    rw [checkCtorsSuccess l env defs s1 s' hprem] at h2
    obtain ⟨h2a, h3⟩ := h2
    exact ⟨h2a.trans h1a, h3⟩
  · rintro ⟨hs, hct⟩
    have hprem : (defs.map (fun d => d.2.1)).Nodup := by
      rw [← typeDefNamesMap defs]
      exact ((checkCtorTenvEvery env defs).1 hct).2.2.2
    refine ⟨(), s, ?_, ?_⟩
    · rw [checkDupsExec_success]
      refine ⟨rfl, ?_⟩
      rw [typeDefNamesMap defs]
      exact hprem
    · rw [checkCtorsSuccess l env defs s s' hprem]
      exact ⟨hs, hct⟩

end Flapjack.Compiler.Inference.InferProps
