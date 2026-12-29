module

public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.EnvMonotone
public import Flapjack.Compiler.Inference.InferProps.LetrecEnv
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.PreservesCheck
public import Flapjack.Compiler.Inference.InferT.Display
public import Flapjack.NamespaceProps
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.Bind
public import Flapjack.NamespaceProps.InstanceIrrelevance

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
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

noncomputable local instance (α : Type) : DecidableEq α := Classical.typeDecidableEq α

private theorem checkTListForall (n : Nat) (uvars : Nat → Prop) (ts : List InferT) :
    checkTList n uvars ts ↔ ∀ t ∈ ts, checkT n uvars t := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

private theorem checkTsMonoAt (ts : List InferT) {a b : Nat} (hle : a ≤ b)
    (h : ∀ t ∈ ts, checkT 0 (fun k => k < a) t) :
    ∀ t ∈ ts, checkT 0 (fun k => k < b) t := by
  intro t ht
  exact checkTMore4.1 t a 0 (h t ht) b hle

mutual
private def PatPost (r : InferT × PatternBindings) (s : InferState) : Prop :=
  (∀ entry ∈ r.2, checkT 0 (fun k => k < s.nextUvar) entry.2) ∧
    checkT 0 (fun k => k < s.nextUvar) r.1

private def PatsPost (r : List InferT × PatternBindings) (s : InferState) : Prop :=
  (∀ entry ∈ r.2, checkT 0 (fun k => k < s.nextUvar) entry.2) ∧
    (∀ t ∈ r.1, checkT 0 (fun k => k < s.nextUvar) t)
end

private theorem patPostMono (r : InferT × PatternBindings) {s s' : InferState}
    (hle : s.nextUvar ≤ s'.nextUvar) (h : PatPost r s) : PatPost r s' := by
  rcases h with ⟨henv, ht⟩
  exact ⟨fun entry he => checkTMore4.1 entry.2 s.nextUvar 0 (henv entry he)
      s'.nextUvar hle,
    checkTMore4.1 r.1 s.nextUvar 0 ht s'.nextUvar hle⟩

private theorem patsPostMono (r : List InferT × PatternBindings) {s s' : InferState}
    (hle : s.nextUvar ≤ s'.nextUvar) (h : PatsPost r s) : PatsPost r s' := by
  rcases h with ⟨henv, hts⟩
  exact ⟨fun entry he => checkTMore4.1 entry.2 s.nextUvar 0 (henv entry he)
      s'.nextUvar hle,
    checkTsMonoAt r.1 hle hts⟩

private theorem yieldsStrengthenPre {P Q : InferState → Prop} {α ε : Type}
    {op : M InferState α ε} {Post : α → InferState → Prop}
    (h : Yields P op Post) : Yields (fun s => P s ∧ Q s) op Post := by
  intro s x s' hr hpre
  exact h s x s' hr hpre.1

private theorem yieldsWeakenPre {P Q : InferState → Prop} {α ε : Type}
    {op : M InferState α ε} {Post : α → InferState → Prop}
    (h : Yields P op Post) (himp : ∀ s, Q s → P s) : Yields Q op Post := by
  intro s x s' hr hq
  exact h s x s' hr (himp s hq)

mutual
/-- The `check_t` walk for pattern inference. -/
private theorem yieldsInferPatternModel (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (p : Pat) :
    Yields (fun _ : InferState => True) (inferPatternModel l cenv p) PatPost := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel]
    apply yieldsBind (Pre := fun _ : InferState => True)
      (Post1 := fun t s => checkT 0 (fun k => k < s.nextUvar) t)
      (hpre := fun _ _ _ _ => trivial)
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
    apply yieldsBind (Pre := fun _ : InferState => True)
      (Post1 := fun t s => checkT 0 (fun k => k < s.nextUvar) t)
      (hpre := fun _ _ _ _ => trivial)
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
      apply yieldsRet
      intro s _
      simp [PatPost]
    | char _ =>
      simp only [inferPatternModel]
      apply yieldsRet
      intro s _
      simp [PatPost]
    | strLit _ =>
      simp only [inferPatternModel]
      apply yieldsRet
      intro s _
      simp [PatPost]
    | word8 _ =>
      simp only [inferPatternModel]
      apply yieldsRet
      intro s _
      simp [PatPost]
    | word64 _ =>
      simp only [inferPatternModel]
      apply yieldsRet
      intro s _
      simp [PatPost]
    | float64 _ =>
      simp only [inferPatternModel]
      exact yieldsFailwith l (ofString "Floats cannot be used in patterns")
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel]
      apply yieldsBind (Pre := fun _ : InferState => True) (Post1 := PatsPost)
        (hpre := fun _ _ _ _ => trivial)
      · exact yieldsInferPatternsModel l cenv ps
      · intro r
        rcases r with ⟨ts, bindings⟩
        apply yieldsRet
        intro s hpre
        rcases hpre with ⟨_, hpost⟩
        rcases hpost with ⟨henv, hts⟩
        refine ⟨henv, ?_⟩
        rw [checkT_app]
        exact (checkTListForall 0 (fun k => k < s.nextUvar) ts).mpr hts
    | some name =>
      simp only [inferPatternModel]
      apply yieldsBind (Pre := fun _ : InferState => True)
        (Post1 := fun (_ : List MlString × List SemanticT × Nat) (_ : InferState) => True)
        (hpre := fun _ _ _ _ => trivial)
      · apply yieldsLookupStEx
        intro s v _ _
        trivial
      · intro p1
        rcases p1 with ⟨tvs, expected, tid⟩
        apply yieldsBind (Pre := fun _ : InferState => True ∧ True)
          (Post1 := PatsPost)
          (hpre := fun _ _ _ _ => ⟨trivial, trivial⟩)
        · exact yieldsStrengthenPre (Q := fun _ => True)
            (yieldsInferPatternsModel l cenv ps)
        · intro p2
          rcases p2 with ⟨actual, bindings⟩
          apply yieldsBind
            (Pre := fun s => (True ∧ True) ∧ PatsPost (actual, bindings) s)
            (Post1 := fun fresh s => ∀ t ∈ fresh,
              checkT 0 (fun k => k < s.nextUvar) t)
            (hpre := fun s s' hle h =>
              ⟨⟨trivial, trivial⟩, patsPostMono (actual, bindings) hle h.2⟩)
          · apply yieldsFreshUvars
            intro s hpre t ht
            rw [List.mem_map] at ht
            rcases ht with ⟨k, hk, rfl⟩
            have hk' : k < tvs.length := by
              simpa using (List.mem_range.mp hk)
            show checkT 0 (fun j => j < s.nextUvar + tvs.length)
              (.uvar (s.nextUvar + k))
            simp only [checkT_uvar]
            omega
          · intro fresh
            apply yieldsIgnoreBind
              (Pre := fun s => ((True ∧ True) ∧ PatsPost (actual, bindings) s) ∧
                (∀ t ∈ fresh, checkT 0 (fun k => k < s.nextUvar) t))
              (Post1 := fun (_ : Unit) (_ : InferState) => True)
              (hpre := fun s s' hle h =>
                ⟨⟨⟨trivial, trivial⟩, patsPostMono (actual, bindings) hle h.1.2⟩,
                  checkTsMonoAt fresh hle h.2⟩)
              (hop := yieldsGuard (decide (actual.length = expected.length)) l
                (MlString.concat [ofString "Constructor ", idToString name,
                  ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                  ofString " arguments, but expected ",
                  .implode (Flapjack.holNumToDecString expected.length)])
                (Post := fun (_ : Unit) (_ : InferState) => True)
                (hpost := fun _ _ => trivial))
              (hnext := by
                apply yieldsIgnoreBind
                  (Pre := fun s => ((True ∧ True) ∧ PatsPost (actual, bindings) s) ∧
                    (∀ t ∈ fresh, checkT 0 (fun k => k < s.nextUvar) t))
                  (Post1 := fun (_ : Unit) (_ : InferState) => True)
                  (hpre := fun s s' hle h =>
                    ⟨⟨⟨trivial, trivial⟩, patsPostMono (actual, bindings) hle h.1.2⟩,
                      checkTsMonoAt fresh hle h.2⟩)
                  (hop := yieldsAddConstraintsModel l actual
                    (expected.map (inferTypeSubst (tvs.zip fresh)))
                    (Post := fun (_ : Unit) (_ : InferState) => True)
                    (hpost := fun _ _ _ _ => trivial))
                  (hnext := by
                    apply yieldsRet
                    intro s hpre
                    rcases hpre with ⟨houter, hfresh⟩
                    rcases houter with ⟨_, hpat⟩
                    rcases hpat with ⟨henv, _⟩
                    refine ⟨henv, ?_⟩
                    rw [checkT_app]
                    exact (checkTListForall 0 (fun k => k < s.nextUvar)
                      fresh).mpr hfresh))
  | pref p =>
    simp only [inferPatternModel]
    apply yieldsBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (hpre := fun _ _ _ _ => trivial)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsRet
      intro s hpre
      rcases hpre with ⟨_, hpat⟩
      rcases hpat with ⟨henv, ht⟩
      exact ⟨henv, by simpa [checkT] using ht⟩
  | pas p name =>
    simp only [inferPatternModel]
    apply yieldsBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (hpre := fun _ _ _ _ => trivial)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsRet
      intro s hpre
      rcases hpre with ⟨_, hpat⟩
      rcases hpat with ⟨henv, ht⟩
      refine ⟨?_, ht⟩
      intro entry hentry
      simp only [List.mem_append, List.mem_singleton] at hentry
      rcases hentry with hb | rfl
      · exact henv entry hb
      · exact ht
  | ptannot p typ =>
    simp only [inferPatternModel]
    apply yieldsBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (hpre := fun _ _ _ _ => trivial)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsBind
        (Pre := fun s => True ∧ PatPost (t, bindings) s)
        (Post1 := fun (_ : SemanticT) (_ : InferState) => True)
        (hpre := fun s s' hle h => ⟨trivial, patPostMono (t, bindings) hle h.2⟩)
      · apply yieldsTypeNameCheckSubst
        intro s v hpre
        trivial
      · intro typ'
        apply yieldsIgnoreBind
          (Pre := fun s => (True ∧ PatPost (t, bindings) s) ∧ True)
          (Post1 := fun (_ : Unit) (_ : InferState) => True)
          (hpre := fun s s' hle h =>
            ⟨⟨trivial, patPostMono (t, bindings) hle h.1.2⟩, trivial⟩)
          (hop := yieldsAddConstraintModel l t (inferTypeSubst [] typ')
            (Post := fun (_ : Unit) (_ : InferState) => True)
            (hpost := fun _ _ _ _ => trivial))
          (hnext := by
            apply yieldsRet
            intro s hpre
            exact hpre.1.2)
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
    apply yieldsBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (hpre := fun _ _ _ _ => trivial)
    · exact yieldsInferPatternModel l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsBind
        (Pre := fun s => True ∧ PatPost (t, bindings) s)
        (Post1 := PatsPost)
        (hpre := fun s s' hle h => ⟨trivial, patPostMono (t, bindings) hle h.2⟩)
      · exact yieldsStrengthenPre (Q := fun s => PatPost (t, bindings) s)
          (yieldsInferPatternsModel l cenv ps)
      · intro r2
        rcases r2 with ⟨ts, rest⟩
        apply yieldsRet
        intro s hpre
        rcases hpre with ⟨hpre1, hpost2⟩
        rcases hpre1 with ⟨_, hpat⟩
        rcases hpat with ⟨henvPat, ht⟩
        rcases hpost2 with ⟨henvRest, htsRest⟩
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
types with all unification variables below the returned counter. -/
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

private abbrev CheckTsPre (ts : List InferT) (s : InferState) : Prop :=
  ∀ x ∈ ts, checkT 0 (fun k => k < s.nextUvar) x

private abbrev CheckTPost (t : InferT) (s : InferState) : Prop :=
  checkT 0 (fun k => k < s.nextUvar) t

private theorem checkTsPreMono (ts : List InferT) (s s' : InferState)
    (hle : s.nextUvar ≤ s'.nextUvar) (h : CheckTsPre ts s) : CheckTsPre ts s' :=
  checkTsMonoAt ts hle h

set_option linter.unusedTactic false in
private theorem checkSimpleResult (op : Op) (s : InferState) :
    checkT 0 (fun k => k < s.nextUvar) (Core.opSimpleConstraints op).2.2 := by
  cases op
  all_goals simp [Core.opSimpleConstraints, Core.tNumOf, Core.wordTc]
  all_goals split
  all_goals simp

private theorem yieldsOneRetNil (l : LocErrInfo) (a b : InferT) (tag : Nat)
    (ts : List InferT) :
    Yields (CheckTsPre ts)
      (ignoreBind (addConstraintModel l a b)
        (ret (state := InferState) (exception := Option Locs × MlString)
          (.app [] tag))) CheckTPost := by
  apply yieldsIgnoreBind (Pre := CheckTsPre ts)
    (Post1 := fun (_ : Unit) (_ : InferState) => True)
    (hpre := checkTsPreMono ts)
  · exact yieldsAddConstraintModel l a b
      (Post := fun (_ : Unit) (_ : InferState) => True)
      (hpost := fun _ _ _ _ => trivial)
  · apply yieldsRet
    intro s _
    simp

private theorem yieldsTwoRetNil (l : LocErrInfo) (a b c d : InferT) (tag : Nat)
    (ts : List InferT) :
    Yields (CheckTsPre ts)
      (ignoreBind (addConstraintModel l a b)
        (ignoreBind (addConstraintModel l c d)
          (ret (state := InferState) (exception := Option Locs × MlString)
            (.app [] tag)))) CheckTPost := by
  apply yieldsIgnoreBind (Pre := CheckTsPre ts)
    (Post1 := fun (_ : Unit) (_ : InferState) => True)
    (hpre := checkTsPreMono ts)
  · exact yieldsAddConstraintModel l a b
      (Post := fun (_ : Unit) (_ : InferState) => True)
      (hpost := fun _ _ _ _ => trivial)
  · apply yieldsIgnoreBind (Pre := CheckTsPre ts)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := checkTsPreMono ts)
    · exact yieldsAddConstraintModel l c d
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsRet
      intro s _
      simp

private theorem yieldsOneRetAppOf (l : LocErrInfo) (a y b : InferT)
    (tag : Nat) (ts : List InferT) (hb : b ∈ ts) :
    Yields (CheckTsPre ts)
      (ignoreBind (addConstraintModel l a y)
        (ret (state := InferState) (exception := Option Locs × MlString)
          (.app [b] tag))) CheckTPost := by
  apply yieldsIgnoreBind (Pre := CheckTsPre ts)
    (Post1 := fun (_ : Unit) (_ : InferState) => True)
    (hpre := checkTsPreMono ts)
  · exact yieldsAddConstraintModel l a y
      (Post := fun (_ : Unit) (_ : InferState) => True)
      (hpost := fun _ _ _ _ => trivial)
  · apply yieldsRet
    intro s hpre
    have hb' : checkT 0 (fun k => k < s.nextUvar) b := hpre b hb
    simpa [checkT] using hb'

private theorem yieldsFreshOneRetId (l : LocErrInfo) (a b : InferT)
    (ts : List InferT) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
        ignoreBind (addConstraintModel l a b)
          (ret (state := InferState) (exception := Option Locs × MlString) r)))
      CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a b
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsRet
      intro s h
      exact h.2

private theorem yieldsFreshOneRetApp (l : LocErrInfo) (a b : InferT) (tag : Nat)
    (ts : List InferT) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
        ignoreBind (addConstraintModel l a b)
          (ret (state := InferState) (exception := Option Locs × MlString)
            (.app [r] tag)))) CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a b
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsRet
      intro s h
      simpa [checkT] using h.2

private theorem yieldsFreshOneRetNil (l : LocErrInfo) (a b : InferT) (tag : Nat)
    (ts : List InferT) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun _ =>
        ignoreBind (addConstraintModel l a b)
          (ret (state := InferState) (exception := Option Locs × MlString)
            (.app [] tag)))) CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a b
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsRet
      intro s _
      simp

private theorem yieldsFreshTwoRetId (l : LocErrInfo) (a b c d : InferT)
    (ts : List InferT) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
        ignoreBind (addConstraintModel l a b)
          (ignoreBind (addConstraintModel l c d)
            (ret (state := InferState) (exception := Option Locs × MlString) r))))
      CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a b
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsIgnoreBind
        (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
        (Post1 := fun (_ : Unit) (_ : InferState) => True)
        (hpre := fun s s' hle h =>
          ⟨checkTsPreMono ts s s' hle h.1,
            checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
      · exact yieldsAddConstraintModel l c d
          (Post := fun (_ : Unit) (_ : InferState) => True)
          (hpost := fun _ _ _ _ => trivial)
      · apply yieldsRet
        intro s h
        exact h.2

private theorem yieldsFreshTwoRetApp (l : LocErrInfo) (a b c d : InferT)
    (tag : Nat) (ts : List InferT) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
        ignoreBind (addConstraintModel l a b)
          (ignoreBind (addConstraintModel l c d)
            (ret (state := InferState) (exception := Option Locs × MlString)
              (.app [r] tag))))) CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a b
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsIgnoreBind
        (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
        (Post1 := fun (_ : Unit) (_ : InferState) => True)
        (hpre := fun s s' hle h =>
          ⟨checkTsPreMono ts s s' hle h.1,
            checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
      · exact yieldsAddConstraintModel l c d
          (Post := fun (_ : Unit) (_ : InferState) => True)
          (hpost := fun _ _ _ _ => trivial)
      · apply yieldsRet
        intro s h
        simpa [checkT] using h.2

private theorem yieldsFreshOne (l : LocErrInfo) (a : InferT)
    (b v : InferT → InferT) (ts : List InferT)
    (hv : ∀ r (s : InferState), checkT 0 (fun k => k < s.nextUvar) r →
      checkT 0 (fun k => k < s.nextUvar) (v r)) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
        ignoreBind (addConstraintModel l a (b r))
          (ret (state := InferState) (exception := Option Locs × MlString) (v r))))
      CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a (b r)
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsRet
      intro s h
      exact hv r s h.2

private theorem yieldsFreshTwo (l : LocErrInfo) (a c : InferT)
    (b d v : InferT → InferT) (ts : List InferT)
    (hv : ∀ r (s : InferState), checkT 0 (fun k => k < s.nextUvar) r →
      checkT 0 (fun k => k < s.nextUvar) (v r)) :
    Yields (CheckTsPre ts)
      (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
        ignoreBind (addConstraintModel l a (b r))
          (ignoreBind (addConstraintModel l c (d r))
            (ret (state := InferState) (exception := Option Locs × MlString) (v r)))))
      CheckTPost := by
  apply yieldsBind (Pre := CheckTsPre ts)
    (Post1 := fun r s => checkT 0 (fun k => k < s.nextUvar) r)
    (hpre := checkTsPreMono ts)
  · apply yieldsFreshUvar
    intro s _
    simp
  · intro r
    apply yieldsIgnoreBind
      (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := fun s s' hle h =>
        ⟨checkTsPreMono ts s s' hle h.1,
          checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
    · exact yieldsAddConstraintModel l a (b r)
        (Post := fun (_ : Unit) (_ : InferState) => True)
        (hpost := fun _ _ _ _ => trivial)
    · apply yieldsIgnoreBind
        (Pre := fun s => CheckTsPre ts s ∧ checkT 0 (fun k => k < s.nextUvar) r)
        (Post1 := fun (_ : Unit) (_ : InferState) => True)
        (hpre := fun s s' hle h =>
          ⟨checkTsPreMono ts s s' hle h.1,
            checkTMore4.1 r s.nextUvar 0 h.2 s'.nextUvar hle⟩)
      · exact yieldsAddConstraintModel l c (d r)
          (Post := fun (_ : Unit) (_ : InferState) => True)
          (hpost := fun _ _ _ _ => trivial)
      · apply yieldsRet
        intro s h
        exact hv r s h.2

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
private theorem yieldsConstrainOpModel (l : LocErrInfo) (op : Op) (ts : List InferT) :
    Yields (CheckTsPre ts) (constrainOpModel l op ts) CheckTPost := by
  unfold constrainOpModel
  dsimp only
  split
  · split
    · exact yieldsFailwith l (Core.opNArgsMessage op ts.length)
    · apply yieldsIgnoreBind (Pre := CheckTsPre ts)
        (Post1 := fun (_ : Unit) (_ : InferState) => True)
        (hpre := checkTsPreMono ts)
      · exact yieldsAddConstraintsModel l ts (Core.opSimpleConstraints op).2.1
          (Post := fun (_ : Unit) (_ : InferState) => True)
          (hpost := fun _ _ _ _ => trivial)
      · apply yieldsRet
        intro s _
        exact checkSimpleResult op s
  · split
    all_goals
      first
      | exact yieldsFailwith l _
      | (apply yieldsRet
         intro s hpre
         simp only [CheckTPost]
         rw [checkT_app]
         simp only [checkTList_cons, checkTList_nil, and_true]
         exact hpre _ (by simp))
      | (apply yieldsRet
         intro s _
         simp)
      | apply yieldsOneRetNil
      | apply yieldsTwoRetNil
      | (apply yieldsOneRetAppOf
         simp)
      | (apply yieldsFreshOne
         intro r s hr
         first
         | exact hr
         | (rw [checkT_app]
            simp only [checkTList_cons, checkTList_nil, and_true]
            exact hr)
         | simp)
      | (apply yieldsFreshTwo
         intro r s hr
         first
         | exact hr
         | (rw [checkT_app]
            simp only [checkTList_cons, checkTList_nil, and_true]
            exact hr)
         | simp)

/-- Original `constrain_op_check_t`: successful primitive-operator constraint
inference returns a type checked against the returned uvar counter. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_check_t"]
theorem constrainOpCheckT {α : Type} (l : LocErrInfo) (tvs : α) (op : Op)
    (ts : List InferT) (t : InferT) (st st' : InferState) :
    constrainOpModel l op ts st =
        ((.success t : Exc InferT (Option Locs × MlString)), st') ∧
      (∀ x ∈ ts, checkT 0 (fun k => k < st.nextUvar) x) →
      checkT 0 (fun k => k < st'.nextUvar) t := by
  have _ : α := tvs
  rintro ⟨hrun, hpre⟩
  have hy := yieldsConstrainOpModel l op ts st t st' hrun hpre
  exact hy.2

private abbrev PreMono (P : InferState → Prop) : Prop :=
  ∀ s s', s.nextUvar ≤ s'.nextUvar → P s → P s'

private theorem preMonoAnd {P Q : InferState → Prop} (hp : PreMono P) (hq : PreMono Q) :
    PreMono (fun s => P s ∧ Q s) := by
  intro s s' hle h
  exact ⟨hp s s' hle h.1, hq s s' hle h.2⟩

private theorem preMonoTrue : PreMono (fun _ : InferState => True) := by
  intro s s' _ _
  trivial

private theorem preMonoCheckT (t : InferT) : PreMono (CheckTPost t) := by
  intro s s' hle h
  exact checkTMore4.1 t s.nextUvar 0 h s'.nextUvar hle

private theorem preMonoCheckTAt (tvs : Nat) (t : InferT) :
    PreMono (fun s => checkT tvs (fun k => k < s.nextUvar) t) := by
  intro s s' hle h
  exact checkTMore4.1 t s.nextUvar tvs h s'.nextUvar hle

private theorem preMonoCheckTs (ts : List InferT) : PreMono (CheckTsPre ts) := by
  intro s s' hle h
  exact checkTsMonoAt ts hle h

private abbrev IenvPre (env : Flapjack.Compiler.Inference.Infer.Env) (s : InferState) : Prop :=
  ienvValOk (fun k => k < s.nextUvar) env.infV

private theorem preMonoIenv (env : Flapjack.Compiler.Inference.Infer.Env) :
    PreMono (IenvPre env) := by
  intro s s' hle h
  exact ienvValOk_more env.infV s.nextUvar h s'.nextUvar hle

private theorem preMonoPat (r : InferT × PatternBindings) : PreMono (PatPost r) := by
  intro s s' hle h
  exact patPostMono r hle h

private theorem preMonoPats (r : List InferT × PatternBindings) : PreMono (PatsPost r) := by
  intro s s' hle h
  exact patsPostMono r hle h

private theorem ienvValOk_nsBind {M N : Type} (uvs : Nat → Prop)
    (env : Namespace M N (Nat × InferT)) (x : N) (t : InferT)
    (h : ienvValOk uvs env ∧ checkT 0 uvs t) :
    ienvValOk uvs (nsBind x (0, t) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsBind
  exact ⟨by simpa using h.2, h.1⟩

private theorem ienvValOk_nsOptBind {M N : Type} (uvs : Nat → Prop)
    (env : Namespace M N (Nat × InferT)) (x : Option N) (t : InferT)
    (h : ienvValOk uvs env ∧ checkT 0 uvs t) :
    ienvValOk uvs (nsOptBind x (0, t) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsOptBind
  refine ⟨?_, h.1⟩
  cases x with
  | none => exact Or.inl rfl
  | some n => exact Or.inr ⟨n, rfl, by simpa using h.2⟩

private theorem ienvValOk_nsAppendBindings {M N : Type}
    (uvs : Nat → Prop) (env : Namespace M N (Nat × InferT))
    (bindings : List (N × InferT))
    (h : ienvValOk uvs env ∧ ∀ entry ∈ bindings, checkT 0 uvs entry.2) :
    ienvValOk uvs
      (nsAppend (alistToNs (bindings.map
        (fun entry => (entry.1, (0, entry.2))))) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsAppend
  constructor
  · apply nsAllAlistToNs
    intro entry hentry
    simp only [List.mem_map] at hentry
    rcases hentry with ⟨orig, horig, rfl⟩
    simpa using h.2 orig horig
  · exact h.1

private theorem memZipWithPair {α β γ : Type} (f : α → β → γ) (xs : List α) :
    ∀ (ys : List β) (z : γ), z ∈ List.zipWith f xs ys →
      ∃ x ∈ xs, ∃ y ∈ ys, z = f x y := by
  induction xs with
  | nil =>
    intro ys z hz
    simp at hz
  | cons x xs ih =>
    intro ys z hz
    cases ys with
    | nil => simp at hz
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · rcases ih ys z hz with ⟨x', hx', y', hy', rfl⟩
        exact ⟨x', by simp [hx'], y', by simp [hy'], rfl⟩

private theorem ienvValOk_appendZipWith
    (uvs : Nat → Prop) (funs : List (VarN × VarN × AstHOL.Exp))
    (uvars : List InferT) (env : Namespace MlString MlString (Nat × InferT))
    (h : ienvValOk uvs env ∧ ∀ y ∈ uvars, checkT 0 uvs y) :
    ienvValOk uvs
      (nsAppend (alistToNs (List.zipWith
        (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsAppend
  constructor
  · apply nsAllAlistToNs
    intro entry hentry
    obtain ⟨x, _, y, hy, hz⟩ := memZipWithPair
      (fun entry uvar => (entry.1, (0, uvar))) funs uvars entry hentry
    rw [hz]
    simpa using h.2 y hy
  · exact h.1

private theorem yieldsAddConstraintUnit {Pre : InferState → Prop}
    (l : LocErrInfo) (a b : InferT) :
    Yields Pre (addConstraintModel l a b) (fun (_ : Unit) (_ : InferState) => True) :=
  yieldsAddConstraintModel l a b (Post := fun _ _ => True)
    (hpost := fun _ _ _ _ => trivial)

private theorem yieldsAddConstraintsUnit {Pre : InferState → Prop}
    (l : LocErrInfo) (ts1 ts2 : List InferT) :
    Yields Pre (addConstraintsModel l ts1 ts2) (fun (_ : Unit) (_ : InferState) => True) :=
  yieldsAddConstraintsModel l ts1 ts2 (Post := fun _ _ => True)
    (hpost := fun _ _ _ _ => trivial)

private theorem yieldsGuardUnit {Pre : InferState → Prop} {error : Type}
    (p : Bool) (l : LocErrInfo) (msg : error) :
    Yields Pre (guard (state := InferState) p l msg)
      (fun (_ : Unit) (_ : InferState) => True) := by
  apply yieldsGuard
  intro s _
  trivial

private theorem yieldsCheckDupsUnit {Pre : InferState → Prop} {α error : Type}
    (l : LocErrInfo) (f : α → error) (xs : List α) :
    Yields Pre (checkDups (state := InferState) (error := error) l f xs)
      (fun (_ : Unit) (_ : InferState) => True) := by
  apply yieldsCheckDups
  intro s _
  trivial

private theorem yieldsTypeNameCheckSubstUnit {Pre : InferState → Prop}
    (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
    (fvs : List MlString) (t : AstT) :
    Yields Pre (typeNameCheckSubst (state := InferState) l f env fvs t)
      (fun (_ : SemanticT) (_ : InferState) => True) := by
  apply yieldsTypeNameCheckSubst
  intro s v _
  trivial

private theorem yieldsFreshUvarCheckT {Pre : InferState → Prop} :
    Yields Pre (freshUvar (ε := Option Locs × MlString)) CheckTPost := by
  apply yieldsFreshUvar
  intro s _
  simp

private theorem yieldsFreshUvarsCheckTs {Pre : InferState → Prop} (n : Nat) :
    Yields Pre (freshUvars (ε := Option Locs × MlString) n) CheckTsPre := by
  apply yieldsFreshUvars
  intro s _ t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨k, hk, rfl⟩
  have hk' : k < n := List.mem_range.mp hk
  show checkT 0 (fun j => j < s.nextUvar + n) (.uvar (s.nextUvar + k))
  simp only [checkT_uvar]
  omega

private theorem yieldsRetAppNil {Pre : InferState → Prop} {ε : Type} (tag : Nat) :
    Yields Pre (ret (state := InferState) (exception := ε) (.app [] tag)) CheckTPost := by
  apply yieldsRet
  intro s _
  simp

private theorem yieldsTwoConstraintsRetNil {Pre : InferState → Prop}
    (hpre : PreMono Pre) (l : LocErrInfo) (a b c d : InferT) (tag : Nat) :
    Yields Pre
      (ignoreBind (addConstraintModel l a b)
        (ignoreBind (addConstraintModel l c d)
          (ret (state := InferState) (exception := Option Locs × MlString)
            (.app [] tag)))) CheckTPost := by
  apply yieldsIgnoreBind (Pre := Pre)
    (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := hpre)
  · exact yieldsAddConstraintUnit l a b
  · apply yieldsIgnoreBind (Pre := Pre)
      (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := hpre)
    · exact yieldsAddConstraintUnit l c d
    · apply yieldsRet
      intro s _
      simp

mutual
/-- The `check_t` walk for expression inference. -/
private theorem yieldsInferExpModel (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (e : AstHOL.Exp) :
    Yields (IenvPre env) (inferExpModel l env e) CheckTPost := by
  cases e with
  | raise e =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpModel l env e
    · intro t2
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t2 s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t2)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t2 s)
        (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := m1)
      · exact yieldsAddConstraintUnit l t2 (.app [] 3)
      · intro u
        cases u
        have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTPost t2 s) ∧ True) :=
          preMonoAnd m1 preMonoTrue
        apply yieldsBind
          (Pre := fun s => (IenvPre env s ∧ CheckTPost t2 s) ∧ True)
          (Post1 := CheckTPost) (hpre := m2)
        · exact yieldsFreshUvarCheckT
        · intro t1
          apply yieldsRet
          intro s hpre
          exact hpre.2
  | handle e pes =>
    simp only [inferExpModel]
    by_cases hpes : pes = []
    · simp only [hpes, ite_true]
      exact yieldsFailwith l (ofString "No patterns in handle")
    · simp only [hpes, ite_false]
      apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
        (hpre := preMonoIenv env)
      · exact yieldsInferExpModel l env e
      · intro t1
        have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t1 s) :=
          preMonoAnd (preMonoIenv env) (preMonoCheckT t1)
        apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
          (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := m1)
        · exact yieldsWeakenPre
            (yieldsInferPesModel l env pes (.app [] 3) t1)
            (fun s h => h.1)
        · intro u
          cases u
          apply yieldsRet
          intro s hpre
          exact hpre.1.2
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
    apply yieldsBind (Pre := IenvPre env)
      (Post1 := fun v s => checkT v.1 (fun k => k < s.nextUvar) v.2)
      (hpre := preMonoIenv env)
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
      have m1 : PreMono (fun s => IenvPre env s ∧
          checkT tvs (fun k => k < s.nextUvar) t) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckTAt tvs t)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧
          checkT tvs (fun k => k < s.nextUvar) t)
        (Post1 := fun uvs s => uvs.length = tvs ∧
          ∀ x ∈ uvs, checkT 0 (fun k => k < s.nextUvar) x)
        (hpre := m1)
      · apply yieldsFreshUvars
        intro s hpre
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
        have m2 : PreMono (fun s => (IenvPre env s ∧
            checkT tvs (fun k => k < s.nextUvar) t) ∧
            (uvs.length = tvs ∧ ∀ x ∈ uvs,
              checkT 0 (fun k => k < s.nextUvar) x)) :=
          preMonoAnd m1
            (preMonoAnd (fun _ _ _ h => h) (preMonoCheckTs uvs))
        apply yieldsRet (Post := CheckTPost)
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
      apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTsPre)
        (hpre := preMonoIenv env)
      · exact yieldsInferExpListModel l env es
      · intro ts
        apply yieldsRet
        intro s hpre
        simp only [CheckTPost]
        rw [checkT_app]
        exact (checkTListForall 0 (fun k => k < s.nextUvar) ts).mpr hpre.2
    | some name =>
      simp only [inferExpModel]
      apply yieldsBind (Pre := IenvPre env)
        (Post1 := fun (_ : List MlString × List SemanticT × Nat)
          (_ : InferState) => True)
        (hpre := preMonoIenv env)
      · apply yieldsLookupStEx
        intro s v _ _
        trivial
      · intro p1
        rcases p1 with ⟨tvs, expected, tid⟩
        have m1 : PreMono (fun s => IenvPre env s ∧ True) :=
          preMonoAnd (preMonoIenv env) preMonoTrue
        apply yieldsBind (Pre := fun s => IenvPre env s ∧ True)
          (Post1 := CheckTsPre) (hpre := m1)
        · exact yieldsWeakenPre (yieldsInferExpListModel l env es)
            (fun s h => h.1)
        · intro actual
          have m2 : PreMono (fun s => (IenvPre env s ∧ True) ∧
              CheckTsPre actual s) :=
            preMonoAnd m1 (preMonoCheckTs actual)
          apply yieldsBind (Pre := fun s => (IenvPre env s ∧ True) ∧
              CheckTsPre actual s)
            (Post1 := fun fresh s => ∀ t ∈ fresh,
              checkT 0 (fun k => k < s.nextUvar) t)
            (hpre := m2)
          · apply yieldsFreshUvars
            intro s hpre t ht
            rw [List.mem_map] at ht
            rcases ht with ⟨k, hk, rfl⟩
            have hk' : k < tvs.length := by
              simpa using (List.mem_range.mp hk)
            show checkT 0 (fun j => j < s.nextUvar + tvs.length)
              (.uvar (s.nextUvar + k))
            simp only [checkT_uvar]
            omega
          · intro fresh
            have m3 : PreMono (fun s => ((IenvPre env s ∧ True) ∧
                CheckTsPre actual s) ∧
                (∀ t ∈ fresh, checkT 0 (fun k => k < s.nextUvar) t)) :=
              preMonoAnd m2 (preMonoCheckTs fresh)
            apply yieldsIgnoreBind
              (Pre := fun s => ((IenvPre env s ∧ True) ∧
                CheckTsPre actual s) ∧
                (∀ t ∈ fresh, checkT 0 (fun k => k < s.nextUvar) t))
              (Post1 := fun (_ : Unit) (_ : InferState) => True)
              (hpre := m3)
              (hop := yieldsGuardUnit (decide (actual.length = expected.length))
                l (MlString.concat [ofString "Constructor ", idToString name,
                  ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                  ofString " arguments, but expected ",
                  .implode (Flapjack.holNumToDecString expected.length)]))
              (hnext := by
                apply yieldsIgnoreBind
                  (Pre := fun s => ((IenvPre env s ∧ True) ∧
                    CheckTsPre actual s) ∧
                    (∀ t ∈ fresh, checkT 0 (fun k => k < s.nextUvar) t))
                  (Post1 := fun (_ : Unit) (_ : InferState) => True)
                  (hpre := m3)
                  (hop := yieldsAddConstraintsUnit l actual
                    (expected.map (inferTypeSubst (tvs.zip fresh))))
                  (hnext := by
                    apply yieldsRet
                    intro s hpre
                    simp only [CheckTPost]
                    rw [checkT_app]
                    exact (checkTListForall 0 (fun k => k < s.nextUvar)
                      fresh).mpr hpre.2))
  | fn x e =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsFreshUvarCheckT
    · intro t1
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t1 s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t1)
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsBind x (0, t1) env.infV }
      have hWeak : Yields (fun s => IenvPre env s ∧ CheckTPost t1 s)
          (inferExpModel l env' e) CheckTPost :=
        yieldsWeakenPre (yieldsInferExpModel l env' e) (fun s h => by
          simpa [env', IenvPre, CheckTPost] using
            ienvValOk_nsBind (fun k => k < s.nextUvar) env.infV x t1
              ⟨h.1, h.2⟩)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
        (Post1 := CheckTPost) (hpre := m1)
      · exact hWeak
      · intro t2
        have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTPost t1 s) ∧
            CheckTPost t2 s) :=
          preMonoAnd m1 (preMonoCheckT t2)
        apply yieldsRet
        intro s hpre
        simp only [CheckTPost]
        rw [checkT_app]
        simp only [checkTList_cons, checkTList_nil, and_true]
        exact ⟨hpre.1.2, hpre.2⟩
  | app op es =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTsPre)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpListModel l env es
    · intro ts
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTsPre ts s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckTs ts)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTsPre ts s)
        (Post1 := CheckTPost) (hpre := m1)
      · exact yieldsWeakenPre (yieldsConstrainOpModel l op ts)
          (fun s h => h.2)
      · intro t
        apply yieldsRet
        intro s hpre
        exact hpre.2
  | log _ e1 e2 =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpModel l env e1
    · intro t1
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t1 s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t1)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
        (Post1 := CheckTPost) (hpre := m1)
      · exact yieldsWeakenPre (yieldsInferExpModel l env e2)
          (fun s h => h.1)
      · intro t2
        have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTPost t1 s) ∧
            CheckTPost t2 s) :=
          preMonoAnd m1 (preMonoCheckT t2)
        exact yieldsTwoConstraintsRetNil m2 l t1 (.app [] 1) t2 (.app [] 1) 1
  | if_ e1 e2 e3 =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpModel l env e1
    · intro t1
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t1 s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t1)
      apply yieldsIgnoreBind (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
        (Post1 := fun (_ : Unit) (_ : InferState) => True)
        (hpre := m1)
      · exact yieldsAddConstraintUnit l t1 (.app [] 1)
      · apply yieldsBind
          (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
          (Post1 := CheckTPost) (hpre := m1)
        · exact yieldsWeakenPre (yieldsInferExpModel l env e2)
            (fun s h => h.1)
        · intro t2
          have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTPost t1 s) ∧
              CheckTPost t2 s) :=
            preMonoAnd m1 (preMonoCheckT t2)
          apply yieldsBind
            (Pre := fun s => (IenvPre env s ∧ CheckTPost t1 s) ∧
              CheckTPost t2 s)
            (Post1 := CheckTPost) (hpre := m2)
          · exact yieldsWeakenPre (yieldsInferExpModel l env e3)
              (fun s h => h.1.1)
          · intro t3
            have m3 : PreMono
                (fun s => ((IenvPre env s ∧ CheckTPost t1 s) ∧
                  CheckTPost t2 s) ∧ CheckTPost t3 s) :=
              preMonoAnd m2 (preMonoCheckT t3)
            apply yieldsIgnoreBind
              (Pre := fun s => ((IenvPre env s ∧ CheckTPost t1 s) ∧
                CheckTPost t2 s) ∧ CheckTPost t3 s)
              (Post1 := fun (_ : Unit) (_ : InferState) => True)
              (hpre := m3)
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
      apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
        (hpre := preMonoIenv env)
      · exact yieldsInferExpModel l env e
      · intro t1
        have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t1 s) :=
          preMonoAnd (preMonoIenv env) (preMonoCheckT t1)
        apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
          (Post1 := CheckTPost) (hpre := m1)
        · exact yieldsFreshUvarCheckT
        · intro t2
          have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTPost t1 s) ∧
              CheckTPost t2 s) :=
            preMonoAnd m1 (preMonoCheckT t2)
          apply yieldsBind
            (Pre := fun s => (IenvPre env s ∧ CheckTPost t1 s) ∧
              CheckTPost t2 s)
            (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := m2)
          · exact yieldsWeakenPre
              (yieldsInferPesModel l env pes t1 t2)
              (fun s h => h.1.1)
          · intro u
            cases u
            apply yieldsRet
            intro s hpre
            exact hpre.1.2
  | let_ x e1 e2 =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpModel l env e1
    · intro t1
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t1 s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t1)
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsOptBind x (0, t1) env.infV }
      have hWeak : Yields (fun s => IenvPre env s ∧ CheckTPost t1 s)
          (inferExpModel l env' e2) CheckTPost :=
        yieldsWeakenPre (yieldsInferExpModel l env' e2) (fun s h => by
          simpa [env', IenvPre, CheckTPost] using
            ienvValOk_nsOptBind (fun k => k < s.nextUvar) env.infV x t1
              ⟨h.1, h.2⟩)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s)
        (Post1 := CheckTPost) (hpre := m1)
      · exact hWeak
      · intro t2
        apply yieldsRet
        intro s hpre
        exact hpre.2
  | letrec funs e =>
    simp only [inferExpModel]
    apply yieldsIgnoreBind (Pre := IenvPre env)
      (Post1 := fun (_ : Unit) (_ : InferState) => True)
      (hpre := preMonoIenv env)
    · exact yieldsCheckDupsUnit l (fun n => MlString.concat
        [ofString "Duplicate function name ", n,
          ofString " in mutually recursive function definition"])
        (funs.map Prod.fst)
    · apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTsPre)
        (hpre := preMonoIenv env)
      · exact yieldsFreshUvarsCheckTs funs.length
      · intro uvars
        have m1 : PreMono (fun s => IenvPre env s ∧ CheckTsPre uvars s) :=
          preMonoAnd (preMonoIenv env) (preMonoCheckTs uvars)
        apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTsPre uvars s)
          (Post1 := fun env' s => IenvPre { env with infV := env' } s)
          (hpre := m1)
        · apply yieldsRet
          intro s hpre
          simpa [IenvPre] using
            ienvValOk_appendZipWith (fun k => k < s.nextUvar) funs uvars
              env.infV ⟨hpre.1, hpre.2⟩
        · intro env'
          have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTsPre uvars s) ∧
              IenvPre { env with infV := env' } s) :=
            preMonoAnd m1 (preMonoIenv { env with infV := env' })
          apply yieldsBind
            (Pre := fun s => (IenvPre env s ∧ CheckTsPre uvars s) ∧
              IenvPre { env with infV := env' } s)
            (Post1 := CheckTsPre) (hpre := m2)
          · exact yieldsWeakenPre
              (yieldsInferFunsModel l { env with infV := env' } funs)
              (fun s h => h.2)
          · intro funsTs
            have m3 : PreMono
                (fun s => ((IenvPre env s ∧ CheckTsPre uvars s) ∧
                  IenvPre { env with infV := env' } s) ∧
                  CheckTsPre funsTs s) :=
              preMonoAnd m2 (preMonoCheckTs funsTs)
            apply yieldsIgnoreBind
              (Pre := fun s => ((IenvPre env s ∧ CheckTsPre uvars s) ∧
                IenvPre { env with infV := env' } s) ∧
                CheckTsPre funsTs s)
              (Post1 := fun (_ : Unit) (_ : InferState) => True)
              (hpre := m3)
            · exact yieldsAddConstraintsUnit l uvars funsTs
            · apply yieldsBind
                (Pre := fun s => ((IenvPre env s ∧ CheckTsPre uvars s) ∧
                  IenvPre { env with infV := env' } s) ∧
                  CheckTsPre funsTs s)
                (Post1 := CheckTPost) (hpre := m3)
              · exact yieldsWeakenPre
                  (yieldsInferExpModel l { env with infV := env' } e)
                  (fun s h => h.1.2)
              · intro t
                apply yieldsRet
                intro s hpre
                exact hpre.2
  | tannot e typ =>
    simp only [inferExpModel]
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpModel l env e
    · intro t'
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t' s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t')
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t' s)
        (Post1 := fun (_ : SemanticT) (_ : InferState) => True)
        (hpre := m1)
      · exact yieldsTypeNameCheckSubstUnit l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          env.infT [] typ
      · intro t''
        have m2 : PreMono (fun s => (IenvPre env s ∧ CheckTPost t' s) ∧ True) :=
          preMonoAnd m1 preMonoTrue
        apply yieldsIgnoreBind
          (Pre := fun s => (IenvPre env s ∧ CheckTPost t' s) ∧ True)
          (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := m2)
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
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsInferExpModel l env e
    · intro t
      have m1 : PreMono (fun s => IenvPre env s ∧ CheckTPost t s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT t)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost t s)
        (Post1 := CheckTsPre) (hpre := m1)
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
    apply yieldsBind (Pre := IenvPre env) (Post1 := PatPost)
      (hpre := preMonoIenv env)
    · exact yieldsWeakenPre (yieldsInferPatternModel l env p)
        (fun s _ => trivial)
    · intro r
      rcases r with ⟨t1', bindings⟩
      have m1 : PreMono (fun s => IenvPre env s ∧
          PatPost (t1', bindings) s) :=
        preMonoAnd (preMonoIenv env) (preMonoPat (t1', bindings))
      apply yieldsIgnoreBind
        (Pre := fun s => IenvPre env s ∧ PatPost (t1', bindings) s)
        (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := m1)
      · exact yieldsCheckDupsUnit l (fun n => MlString.concat
          [ofString "Duplicate variable ", n, ofString " in pattern"])
          (bindings.map Prod.fst)
      · apply yieldsBind
          (Pre := fun s => IenvPre env s ∧ PatPost (t1', bindings) s)
          (Post1 := fun (_ : Unit) (_ : InferState) => True) (hpre := m1)
        · exact yieldsAddConstraintUnit l t1 t1'
        · intro u
          cases u
          have m2 : PreMono
              (fun s => (IenvPre env s ∧ PatPost (t1', bindings) s) ∧ True) :=
            preMonoAnd m1 preMonoTrue
          let env' : Flapjack.Compiler.Inference.Infer.Env :=
            { env with infV := nsAppend (alistToNs (bindings.map
                (fun entry => (entry.1, (0, entry.2))))) env.infV }
          have hWeak : Yields
              (fun s => (IenvPre env s ∧ PatPost (t1', bindings) s) ∧ True)
              (inferExpModel l env' e) CheckTPost :=
            yieldsWeakenPre (yieldsInferExpModel l env' e) (fun s h => by
              simpa [env', IenvPre] using
                ienvValOk_nsAppendBindings (fun k => k < s.nextUvar)
                  env.infV bindings ⟨h.1.1, h.1.2.1⟩)
          apply yieldsBind
            (Pre := fun s => (IenvPre env s ∧ PatPost (t1', bindings) s) ∧ True)
            (Post1 := CheckTPost) (hpre := m2)
          · exact hWeak
          · intro t2'
            have m3 : PreMono
                (fun s => ((IenvPre env s ∧ PatPost (t1', bindings) s) ∧
                  True) ∧ CheckTPost t2' s) :=
              preMonoAnd m2 (preMonoCheckT t2')
            apply yieldsBind
              (Pre := fun s => ((IenvPre env s ∧
                PatPost (t1', bindings) s) ∧ True) ∧ CheckTPost t2' s)
              (Post1 := fun (_ : Unit) (_ : InferState) => True)
              (hpre := m3)
            · exact yieldsAddConstraintUnit l t2 t2'
            · intro u2
              cases u2
              have m4 : PreMono
                  (fun s => (((IenvPre env s ∧
                    PatPost (t1', bindings) s) ∧ True) ∧
                    CheckTPost t2' s) ∧ True) :=
                preMonoAnd m3 preMonoTrue
              apply yieldsBind
                (Pre := fun s => (((IenvPre env s ∧
                  PatPost (t1', bindings) s) ∧ True) ∧
                  CheckTPost t2' s) ∧ True)
                (Post1 := fun (_ : Unit) (_ : InferState) => True)
                (hpre := m4)
              · exact yieldsWeakenPre
                  (yieldsInferPesModel l env pes t1 t2)
                  (fun s h => h.1.1.1.1)
              · intro u3
                cases u3
                apply yieldsRet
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
    apply yieldsBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (hpre := preMonoIenv env)
    · exact yieldsFreshUvarCheckT
    · intro uvar
      have m0 : PreMono (fun s => IenvPre env s ∧ CheckTPost uvar s) :=
        preMonoAnd (preMonoIenv env) (preMonoCheckT uvar)
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsBind x (0, uvar) env.infV }
      have hWeak : Yields (fun s => IenvPre env s ∧ CheckTPost uvar s)
          (inferExpModel l env' e) CheckTPost :=
        yieldsWeakenPre (yieldsInferExpModel l env' e) (fun s h => by
          simpa [env', IenvPre, CheckTPost] using
            ienvValOk_nsBind (fun k => k < s.nextUvar) env.infV x uvar
              ⟨h.1, h.2⟩)
      apply yieldsBind (Pre := fun s => IenvPre env s ∧ CheckTPost uvar s)
        (Post1 := CheckTPost) (hpre := m0)
      · exact hWeak
      · intro t
        have m1 : PreMono (fun s => (IenvPre env s ∧ CheckTPost uvar s) ∧
            CheckTPost t s) :=
          preMonoAnd m0 (preMonoCheckT t)
        apply yieldsBind
          (Pre := fun s => (IenvPre env s ∧ CheckTPost uvar s) ∧
            CheckTPost t s)
          (Post1 := CheckTsPre) (hpre := m1)
        · exact yieldsWeakenPre (yieldsInferFunsModel l env funs)
            (fun s h => h.1.1)
        · intro ts
          have m2 : PreMono
              (fun s => ((IenvPre env s ∧ CheckTPost uvar s) ∧
                CheckTPost t s) ∧ CheckTsPre ts s) :=
            preMonoAnd m1 (preMonoCheckTs ts)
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
checked type with every unification variable below the returned counter. -/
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
