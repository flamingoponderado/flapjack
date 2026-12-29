module

public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.EnvMonotone
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.PreservesCheck
public import Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
public import Flapjack.Compiler.Inference.InferT.Display
public import Flapjack.NamespaceProps
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.Bind
public import Flapjack.NamespaceProps.InstanceIrrelevance
import Aesop

@[expose] public section

/-! The `check_t` invariant for pattern and expression inference. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

private theorem yieldsRetPatNil (tag : Nat) :
    Yields (fun _ : InferState => True)
      (ret (state := InferState) (exception := Option Locs × MlString)
        (.app [] tag, ([] : PatternBindings))) PatPost := by
  apply yieldsRet
  intro s _
  simp [PatPost]

mutual
/-- The `check_t` walk for pattern inference. -/
private theorem yieldsInferPatternModel (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (p : Pat) :
    Yields (fun _ : InferState => True) (inferPatternModel l cenv p) PatPost := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · apply yieldsFreshUvar
      intro s _
      simp
    · intro t
      apply yieldsRet
      intro s hpre
      rcases hpre with ⟨_, ht⟩
      refine ⟨?_, ht⟩
      intro entry hentry
      simp only [List.mem_singleton] at hentry
      rw [hentry]
      exact ht
  | pany =>
    simp only [inferPatternModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · apply yieldsFreshUvar
      intro s _
      simp
    · intro t
      apply yieldsRet
      intro s hpre
      rcases hpre with ⟨_, ht⟩
      exact ⟨fun entry he => by simp at he, ht⟩
  | plit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferPatternModel]
      exact yieldsRetPatNil 5
    | char _ =>
      simp only [inferPatternModel]
      exact yieldsRetPatNil 2
    | strLit _ =>
      simp only [inferPatternModel]
      exact yieldsRetPatNil 8
    | word8 _ =>
      simp only [inferPatternModel]
      exact yieldsRetPatNil 12
    | word64 _ =>
      simp only [inferPatternModel]
      exact yieldsRetPatNil 11
    | float64 _ =>
      simp only [inferPatternModel]
      exact yieldsFailwith l (ofString "Floats cannot be used in patterns")
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel]
      refine yieldsBind (Post1 := PatsPost) (hop := ?_) (hnext := ?_)
      · exact yieldsInferPatternsModel l cenv ps
      · intro r
        rcases r with ⟨ts, bindings⟩
        apply yieldsRet
        intro s hpre
        rcases hpre with ⟨_, henv, hts⟩
        refine ⟨henv, ?_⟩
        rw [checkT_app]
        exact (checkTListForall 0 (fun k => k < s.nextUvar) ts).mpr hts
    | some name =>
      simp only [inferPatternModel]
      refine yieldsBind
        (Post1 := fun (_ : List MlString × List SemanticT × Nat)
          (_ : InferState) => True) (hop := ?_) (hnext := ?_)
      · apply yieldsLookupStEx
        intro s v _ _
        trivial
      · intro p1
        rcases p1 with ⟨tvs, expected, tid⟩
        refine yieldsBind (Post1 := PatsPost) (hop := ?_) (hnext := ?_)
        · exact yieldsWeakenPre (yieldsInferPatternsModel l cenv ps)
            (fun _ _ => trivial)
        · intro p2
          rcases p2 with ⟨actual, bindings⟩
          refine yieldsBind (Post1 := fun fresh s => CheckTsPre fresh s) (hop := ?_) (hnext := ?_)
          · apply yieldsFreshUvars
            intro s _ t ht
            rw [List.mem_map] at ht
            rcases ht with ⟨k, hk, rfl⟩
            have hk' : k < tvs.length := by
              simpa using (List.mem_range.mp hk)
            show checkT 0 (fun j => j < s.nextUvar + tvs.length)
              (.uvar (s.nextUvar + k))
            simp only [checkT_uvar]
            omega
          · intro fresh
            refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
            · exact yieldsGuardUnit (decide (actual.length = expected.length)) l
                (MlString.concat [ofString "Constructor ", idToString name,
                  ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                  ofString " arguments, but expected ",
                  .implode (Flapjack.holNumToDecString expected.length)])
            · refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
              · exact yieldsAddConstraintsUnit l actual
                  (expected.map (inferTypeSubst (tvs.zip fresh)))
              · apply yieldsRet
                intro s hpre
                rcases hpre with ⟨⟨_, hpat⟩, hfresh⟩
                rcases hpat with ⟨henv, _⟩
                refine ⟨henv, ?_⟩
                rw [checkT_app]
                exact (checkTListForall 0 (fun k => k < s.nextUvar)
                  fresh).mpr hfresh
  | pref p =>
    simp only [inferPatternModel]
    refine yieldsBind (Post1 := PatPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsRet
      intro s hpre
      rcases hpre with ⟨_, henv, ht⟩
      exact ⟨henv, by simpa [checkT] using ht⟩
  | pas p name =>
    simp only [inferPatternModel]
    refine yieldsBind (Post1 := PatPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsRet
      intro s hpre
      rcases hpre with ⟨_, henvPat, ht⟩
      refine ⟨?_, ht⟩
      intro entry hentry
      simp only [List.mem_append, List.mem_singleton] at hentry
      rcases hentry with hb | rfl
      · exact henvPat entry hb
      · exact ht
  | ptannot p typ =>
    simp only [inferPatternModel]
    refine yieldsBind (Post1 := PatPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      refine yieldsBind (Post1 := fun (_ : SemanticT) (_ : InferState) => True)
        (hop := ?_) (hnext := ?_)
      · exact yieldsTypeNameCheckSubstUnit l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          cenv.infT [] typ
      · intro typ'
        refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
        · exact yieldsAddConstraintUnit l t (inferTypeSubst [] typ')
        · apply yieldsRet
          intro s hpre
          rcases hpre with ⟨hpre, _⟩
          exact hpre.2
termination_by sizeOf p

/-- The `check_t` walk for pattern-list inference. -/
private theorem yieldsInferPatternsModel (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (ps : List Pat) :
    Yields (fun _ : InferState => True) (inferPatternsModel l cenv ps) PatsPost := by
  cases ps with
  | nil =>
    simp only [inferPatternsModel]
    apply yieldsRet
    intro s _
    exact ⟨fun entry he => by simp at he, fun t ht => by simp at ht⟩
  | cons p ps =>
    simp only [inferPatternsModel]
    refine yieldsBind (Post1 := PatPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      refine yieldsBind (Post1 := PatsPost) (hop := ?_) (hnext := ?_)
      · exact yieldsWeakenPre (yieldsInferPatternsModel l cenv ps)
          (fun _ _ => trivial)
      · intro r2
        rcases r2 with ⟨ts, rest⟩
        apply yieldsRet
        intro s hpre
        rcases hpre with ⟨hpre1, henvRest, htsRest⟩
        rcases hpre1 with ⟨_, henvPat, ht⟩
        refine ⟨?_, ?_⟩
        · intro entry hentry
          simp only [List.mem_append] at hentry
          rcases hentry with hrest | hbind
          · exact henvRest entry hrest
          · exact henvPat entry hbind
        · intro ty hty
          simp only [List.mem_cons] at hty
          rcases hty with rfl | hts
          · exact ht
          · exact htsRest ty hts
termination_by sizeOf ps
end

/-- Original `infer_p_check_t`: successful pattern inference returns checked
types with all unification variables below the returned counter.
Length note: HOL is 84 lines from the Theorem line through QED (1413-1496);
the proof shares the Yields/pre_mono helpers in Keeps.lean (1161 lines) and
the CheckT.lean total is 767 lines for all three theorems (together 1914
lines versus 2452 before shortening, disclosed per Q27). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_check_t"]
theorem inferPatternCheckT :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      (∀ entry ∈ env, checkT 0 (fun k => k < st'.nextUvar) entry.2) ∧
        checkT 0 (fun k => k < st'.nextUvar) t) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      (∀ entry ∈ env, checkT 0 (fun k => k < st'.nextUvar) entry.2) ∧
        (∀ t ∈ ts, checkT 0 (fun k => k < st'.nextUvar) t)) := by
  constructor
  · intro l cenv p st t env st' h
    exact (yieldsInferPatternModel l cenv p st (t, env) st' h trivial).2
  · intro l cenv ps st ts env st' h
    exact (yieldsInferPatternsModel l cenv ps st (ts, env) st' h trivial).2

/-- Original `constrain_op_check_t`: successful primitive-operator constraint
inference returns a type checked against the returned uvar counter.
Length note: HOL is 15 lines from the Theorem line through QED (1864-1878);
the Lean proof uses constrainOpSuccess and Aesop with the shared Keeps.lean
Yields/pre_mono layer (CheckT.lean and Keeps.lean total 1928 lines across the
three theorems, down from 2452 before shortening, disclosed per Q27). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_check_t"]
theorem constrainOpCheckT {α : Type} (l : LocErrInfo) (tvs : α) (op : Op)
    (ts : List InferT) (t : InferT) (st st' : InferState) :
    constrainOpModel l op ts st =
        ((.success t : Exc InferT (Option Locs × MlString)), st') ∧
      (∀ x ∈ ts, checkT 0 (fun k => k < st.nextUvar) x) →
      checkT 0 (fun k => k < st'.nextUvar) t := by
  have _ : α := tvs
  rintro ⟨hrun, hpre⟩
  rw [constrainOpSuccess l op ts st t st'] at hrun
  aesop (add simp [checkT_app, checkTList_cons, checkTList_nil, checkT_uvar,
    freshUvarSuccess, failwithSuccess, retSuccess, bindSuccess, ignoreBindSuccess,
    addConstraintSuccess, addConstraintsSuccess])

private theorem yieldsConstrainOpModel (l : LocErrInfo) (op : Op) (ts : List InferT) :
    Yields (CheckTsPre ts) (constrainOpModel l op ts) CheckTPost := by
  intro s t s' hrun hpre
  exact ⟨constrainOpNextUvarMono l op ts s t s' hrun,
    constrainOpCheckT l () op ts t s s' ⟨hrun, hpre⟩⟩

mutual
/-- The `check_t` walk for expression inference. -/
private theorem yieldsInferExpModel (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (e : AstHOL.Exp) :
    Yields (IenvPre env) (inferExpModel l env e) CheckTPost := by
  cases e with
  | raise e =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpModel l env e
    · intro t2
      refine yieldsSkip (hop := ?_) (hnext := ?_)
      · exact yieldsAddConstraintUnit l t2 (.app [] 3)
      · refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
        · exact yieldsFreshUvarCheckT
        · intro t1
          apply yieldsRet
          intro s hpre
          rcases hpre with ⟨_, ht1⟩
          exact ht1
  | handle e pes =>
    simp only [inferExpModel]
    by_cases hpes : pes = []
    · simp only [hpes, ite_true]
      exact yieldsFailwith l (ofString "No patterns in handle")
    · simp only [hpes, ite_false]
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact yieldsInferExpModel l env e
      · intro t1
        refine yieldsSkip (hop := ?_) (hnext := ?_)
        · exact yieldsWeakenPre
            (yieldsInferPesModel l env pes (.app [] 3) t1)
            (fun s h => h.1)
        · apply yieldsRet
          intro s hpre
          exact hpre.2
  | lit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferExpModel]
      exact yieldsRetAppNil 5
    | char _ =>
      simp only [inferExpModel]
      exact yieldsRetAppNil 2
    | strLit _ =>
      simp only [inferExpModel]
      exact yieldsRetAppNil 8
    | word8 _ =>
      simp only [inferExpModel]
      exact yieldsRetAppNil 12
    | word64 _ =>
      simp only [inferExpModel]
      exact yieldsRetAppNil 11
    | float64 _ =>
      simp only [inferExpModel]
      exact yieldsRetAppNil 14
  | var id =>
    simp only [inferExpModel]
    refine yieldsBind
      (Post1 := fun v s => checkT v.1 (fun k => k < s.nextUvar) v.2)
      (hop := ?_) (hnext := ?_)
    · apply yieldsLookupStEx
      intro s v hpre hlook
      unfold IenvPre ienvValOk at hpre
      have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
        (Flapjack.Basis.Pure.MlString.instDecidableEqMlString)
        (Flapjack.Compiler.Inference.Infer.instDecidableEq_flapjack MlString)
        (Flapjack.Basis.Pure.MlString.instDecidableEqMlString)
        (Flapjack.Compiler.Inference.Infer.instDecidableEq_flapjack MlString)
        env.infV id
      rw [irrel] at hlook
      exact hpre id v hlook
    · intro p1
      rcases p1 with ⟨tvs, t⟩
      refine yieldsBind
        (Post1 := fun uvs s => uvs.length = tvs ∧ CheckTsPre uvs s)
          (hop := ?_) (hnext := ?_)
      · apply yieldsFreshUvars
        intro s _
        constructor
        · simp
        · intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨k, hk, rfl⟩
          have hk' : k < tvs := List.mem_range.mp hk
          show checkT 0 (fun j => j < s.nextUvar + tvs)
            (.uvar (s.nextUvar + k))
          simp only [checkT_uvar]
          omega
      · intro uvs
        apply yieldsRet
        intro s hpre
        rcases hpre with ⟨⟨_, ht⟩, hlen, huvars⟩
        apply checkTInferDeBruijnSubst uvs t 0 (fun k => k < s.nextUvar)
        constructor
        · simpa [hlen] using ht
        · exact huvars
  | con cn es =>
    cases cn with
    | none =>
      simp only [inferExpModel]
      refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
      · exact yieldsInferExpListModel l env es
      · intro ts
        apply yieldsRet
        intro s hpre
        simp only [CheckTPost]
        rw [checkT_app]
        exact (checkTListForall 0 (fun k => k < s.nextUvar) ts).mpr hpre.2
    | some name =>
      simp only [inferExpModel]
      refine yieldsBind
        (Post1 := fun (_ : List MlString × List SemanticT × Nat)
          (_ : InferState) => True) (hop := ?_) (hnext := ?_)
      · apply yieldsLookupStEx
        intro s v _ _
        trivial
      · intro p1
        rcases p1 with ⟨tvs, expected, tid⟩
        refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
        · exact yieldsWeakenPre (yieldsInferExpListModel l env es)
            (fun s h => h.1)
        · intro actual
          refine yieldsBind (Post1 := fun fresh s => CheckTsPre fresh s) (hop := ?_) (hnext := ?_)
          · apply yieldsFreshUvars
            intro s _ t ht
            rw [List.mem_map] at ht
            rcases ht with ⟨k, hk, rfl⟩
            have hk' : k < tvs.length := by
              simpa using (List.mem_range.mp hk)
            show checkT 0 (fun j => j < s.nextUvar + tvs.length)
              (.uvar (s.nextUvar + k))
            simp only [checkT_uvar]
            omega
          · intro fresh
            refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
            · exact yieldsGuardUnit (decide (actual.length = expected.length)) l
                (MlString.concat [ofString "Constructor ", idToString name,
                  ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                  ofString " arguments, but expected ",
                  .implode (Flapjack.holNumToDecString expected.length)])
            · refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
              · exact yieldsAddConstraintsUnit l actual
                  (expected.map (inferTypeSubst (tvs.zip fresh)))
              · apply yieldsRet
                intro s hpre
                simp only [CheckTPost]
                rw [checkT_app]
                exact (checkTListForall 0 (fun k => k < s.nextUvar)
                  fresh).mpr hpre.2
  | fn x e =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsFreshUvarCheckT
    · intro t1
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsBind x (0, t1) env.infV }
      have hWeak : Yields (fun s => IenvPre env s ∧ CheckTPost t1 s)
          (inferExpModel l env' e) CheckTPost :=
        yieldsWeakenPre (yieldsInferExpModel l env' e) (fun s h => by
          simpa [env', IenvPre, CheckTPost] using
            ienvValOk_nsBind (fun k => k < s.nextUvar) env.infV x t1
              ⟨h.1, h.2⟩)
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact hWeak
      · intro t2
        apply yieldsRet
        intro s hpre
        simp only [CheckTPost]
        rw [checkT_app]
        simp only [checkTList_cons, checkTList_nil, and_true]
        exact ⟨hpre.1.2, hpre.2⟩
  | app op es =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpListModel l env es
    · intro ts
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact yieldsWeakenPre (yieldsConstrainOpModel l op ts)
          (fun s h => h.2)
      · intro t
        apply yieldsRet
        intro s hpre
        exact hpre.2
  | log _ e1 e2 =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpModel l env e1
    · intro t1
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact yieldsWeakenPre (yieldsInferExpModel l env e2)
          (fun s h => h.1)
      · intro t2
        refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
        · exact yieldsAddConstraintUnit l t1 (.app [] 1)
        · refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
          · exact yieldsAddConstraintUnit l t2 (.app [] 1)
          · apply yieldsRet
            intro s _
            simp
  | if_ e1 e2 e3 =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpModel l env e1
    · intro t1
      refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
      · exact yieldsAddConstraintUnit l t1 (.app [] 1)
      · refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
        · exact yieldsWeakenPre (yieldsInferExpModel l env e2)
            (fun s h => h.1)
        · intro t2
          refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
          · exact yieldsWeakenPre (yieldsInferExpModel l env e3)
              (fun s h => h.1.1)
          · intro t3
            refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
            · exact yieldsAddConstraintUnit l t2 t3
            · apply yieldsRet
              intro s hpre
              exact hpre.1.2
  | mat e pes =>
    simp only [inferExpModel]
    by_cases hpes : pes = []
    · simp only [hpes, ite_true]
      exact yieldsFailwith l (ofString "No patterns in case")
    · simp only [hpes, ite_false]
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact yieldsInferExpModel l env e
      · intro t1
        refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
        · exact yieldsFreshUvarCheckT
        · intro t2
          refine yieldsSkip (hop := ?_) (hnext := ?_)
          · exact yieldsWeakenPre (yieldsInferPesModel l env pes t1 t2)
              (fun s h => h.1.1)
          · apply yieldsRet
            intro s hpre
            exact hpre.2
  | let_ x e1 e2 =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpModel l env e1
    · intro t1
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsOptBind x (0, t1) env.infV }
      have hWeak : Yields (fun s => IenvPre env s ∧ CheckTPost t1 s)
          (inferExpModel l env' e2) CheckTPost :=
        yieldsWeakenPre (yieldsInferExpModel l env' e2) (fun s h => by
          simpa [env', IenvPre, CheckTPost] using
            ienvValOk_nsOptBind (fun k => k < s.nextUvar) env.infV x t1
              ⟨h.1, h.2⟩)
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact hWeak
      · intro t2
        apply yieldsRet
        intro s hpre
        exact hpre.2
  | letrec funs e =>
    simp only [inferExpModel]
    refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
    · exact yieldsCheckDupsUnit l (fun n => MlString.concat
        [ofString "Duplicate function name ", n,
          ofString " in mutually recursive function definition"])
        (funs.map Prod.fst)
    · refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
      · exact yieldsFreshUvarsCheckTs funs.length
      · intro uvars
        refine yieldsBind
          (Post1 := fun env' s => IenvPre { env with infV := env' } s)
            (hop := ?_) (hnext := ?_)
        · apply yieldsRet
          intro s hpre
          simpa [IenvPre] using
            ienvValOk_appendZipWith (fun k => k < s.nextUvar) funs uvars
              env.infV ⟨hpre.1, hpre.2⟩
        · intro env'
          refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
          · exact yieldsWeakenPre
              (yieldsInferFunsModel l { env with infV := env' } funs)
              (fun s h => h.2)
          · intro funsTs
            refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
            · exact yieldsAddConstraintsUnit l uvars funsTs
            · refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
              · exact yieldsWeakenPre
                  (yieldsInferExpModel l { env with infV := env' } e)
                  (fun s h => h.1.2)
              · intro t
                apply yieldsRet
                intro s hpre
                exact hpre.2
  | tannot e typ =>
    simp only [inferExpModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpModel l env e
    · intro t'
      refine yieldsBind (Post1 := fun (_ : SemanticT) (_ : InferState) => True)
        (hop := ?_) (hnext := ?_)
      · exact yieldsTypeNameCheckSubstUnit l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          env.infT [] typ
      · intro t''
        refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
        · exact yieldsAddConstraintUnit l t' (inferTypeSubst [] t'')
        · apply yieldsRet
          intro s hpre
          exact hpre.1.2
  | lannot e newLoc =>
    simp only [inferExpModel]
    exact yieldsInferExpModel { l with loc := some newLoc } env e
termination_by sizeOf e

/-- The `check_t` walk for expression-list inference. -/
private theorem yieldsInferExpListModel (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (es : List AstHOL.Exp) :
    Yields (IenvPre env) (inferExpListModel l env es) CheckTsPre := by
  cases es with
  | nil =>
    simp only [inferExpListModel]
    apply yieldsRet
    intro s _ t ht
    simp at ht
  | cons e es =>
    simp only [inferExpListModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsInferExpModel l env e
    · intro t
      refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
      · exact yieldsWeakenPre (yieldsInferExpListModel l env es)
          (fun s h => h.1)
      · intro ts
        apply yieldsRet
        intro s hpre x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hts
        · exact hpre.1.2
        · exact hpre.2 x hts
termination_by sizeOf es

/-- The `check_t` walk for pattern-expression list inference. -/
private theorem yieldsInferPesModel (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env)
    (pes : List (Pat × AstHOL.Exp)) (t1 t2 : InferT) :
    Yields (IenvPre env) (inferPesModel l env pes t1 t2)
      (fun (_ : Unit) (_ : InferState) => True) := by
  cases pes with
  | nil =>
    simp only [inferPesModel]
    apply yieldsRet
    intro s _
    trivial
  | cons pe pes =>
    rcases pe with ⟨p, e⟩
    simp only [inferPesModel]
    refine yieldsBind (Post1 := PatPost) (hop := ?_) (hnext := ?_)
    · exact yieldsWeakenPre (yieldsInferPatternModel l env p)
        (fun _ _ => trivial)
    · intro r
      rcases r with ⟨t1', bindings⟩
      refine yieldsIgnoreBind (hop := ?_) (hnext := ?_)
      · exact yieldsCheckDupsUnit l (fun n => MlString.concat
          [ofString "Duplicate variable ", n, ofString " in pattern"])
          (bindings.map Prod.fst)
      · refine yieldsSkip (hop := ?_) (hnext := ?_)
        · exact yieldsAddConstraintUnit l t1 t1'
        · let env' : Flapjack.Compiler.Inference.Infer.Env :=
            { env with infV := nsAppend (alistToNs (bindings.map
                (fun entry => (entry.1, (0, entry.2))))) env.infV }
          have hWeak : Yields (fun s => IenvPre env s ∧
              PatPost (t1', bindings) s)
              (inferExpModel l env' e) CheckTPost :=
            yieldsWeakenPre (yieldsInferExpModel l env' e) (fun s h => by
              simpa [env', IenvPre] using
                ienvValOk_nsAppendBindings (fun k => k < s.nextUvar)
                  env.infV bindings ⟨h.1, h.2.1⟩)
          refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
          · exact hWeak
          · intro t2'
            refine yieldsSkip (hop := ?_) (hnext := ?_)
            · exact yieldsAddConstraintUnit l t2 t2'
            · refine yieldsSkip (hop := ?_) (hnext := ?_)
              · exact yieldsWeakenPre
                  (yieldsInferPesModel l env pes t1 t2)
                  (fun s h => h.1.1)
              · apply yieldsRet
                intro s _
                trivial
termination_by sizeOf pes

/-- The `check_t` walk for mutually recursive function-list inference. -/
private theorem yieldsInferFunsModel (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env)
    (funs : List (VarN × VarN × AstHOL.Exp)) :
    Yields (IenvPre env) (inferFunsModel l env funs) CheckTsPre := by
  cases funs with
  | nil =>
    simp only [inferFunsModel]
    apply yieldsRet
    intro s _ t ht
    simp at ht
  | cons entry funs =>
    rcases entry with ⟨f, x, e⟩
    simp only [inferFunsModel]
    refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
    · exact yieldsFreshUvarCheckT
    · intro uvar
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsBind x (0, uvar) env.infV }
      have hWeak : Yields (fun s => IenvPre env s ∧ CheckTPost uvar s)
          (inferExpModel l env' e) CheckTPost :=
        yieldsWeakenPre (yieldsInferExpModel l env' e) (fun s h => by
          simpa [env', IenvPre, CheckTPost] using
            ienvValOk_nsBind (fun k => k < s.nextUvar) env.infV x uvar
              ⟨h.1, h.2⟩)
      refine yieldsBind (Post1 := CheckTPost) (hop := ?_) (hnext := ?_)
      · exact hWeak
      · intro t
        refine yieldsBind (Post1 := CheckTsPre) (hop := ?_) (hnext := ?_)
        · exact yieldsWeakenPre (yieldsInferFunsModel l env funs)
            (fun s h => h.1.1)
        · intro ts
          apply yieldsRet
          intro s hpre z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hts
          · rw [checkT_app]
            simp only [checkTList_cons, checkTList_nil, and_true]
            exact ⟨hpre.1.1.2, hpre.1.2⟩
          · exact hpre.2 z hts
termination_by sizeOf funs
end

/-- Original `infer_e_check_t`: successful expression inference returns a
checked type with every unification variable below the returned counter.
Length note: HOL is 114 lines from the Theorem line through QED (1721-1834);
the proof shares the Yields/pre_mono/helper layer in Keeps.lean and the
CheckT.lean total is 767 lines for all three theorems (together 1928 lines
versus 2452 before shortening, disclosed per Q27). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_check_t"]
theorem inferExpCheckT :
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (e : AstHOL.Exp) (st st' : InferState) (t : InferT),
      inferExpModel l ienv e st = (.success t, st') ∧
        ienvValOk (fun k => k < st.nextUvar) ienv.infV →
      checkT 0 (fun k => k < st'.nextUvar) t) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (es : List AstHOL.Exp) (st st' : InferState) (ts : List InferT),
      inferExpListModel l ienv es st = (.success ts, st') ∧
        ienvValOk (fun k => k < st.nextUvar) ienv.infV →
      ∀ t ∈ ts, checkT 0 (fun k => k < st'.nextUvar) t) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (pes : List (Pat × AstHOL.Exp)) (t1 t2 : InferT) (st st' : InferState),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') ∧
        ienvValOk (fun k => k < st.nextUvar) ienv.infV →
      True) ∧
    ∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × AstHOL.Exp)) (st st' : InferState)
      (ts' : List InferT),
      inferFunsModel l ienv funs st = (.success ts', st') ∧
        ienvValOk (fun k => k < st.nextUvar) ienv.infV →
      ∀ t ∈ ts', checkT 0 (fun k => k < st'.nextUvar) t := by
  constructor
  · intro l ienv e st st' t h
    exact (yieldsInferExpModel l ienv e st t st' h.1 h.2).2
  constructor
  · intro l ienv es st st' ts h
    exact (yieldsInferExpListModel l ienv es st ts st' h.1 h.2).2
  constructor
  · intro l ienv pes t1 t2 st st' h
    exact (yieldsInferPesModel l ienv pes t1 t2 st () st' h.1 h.2).2
  · intro l ienv funs st st' ts' h
    exact (yieldsInferFunsModel l ienv funs st ts' st' h.1 h.2).2

end Flapjack.Compiler.Inference.InferProps
