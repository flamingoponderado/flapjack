module

public import Flapjack.Compiler.Inference.InferSound
public import Flapjack.Compiler.Inference.Infer.Declaration
public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.Compiler.Inference.InferESound.Expression
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.ConstraintLemmas
public import Flapjack.Compiler.Inference.InferEComplete.WalkstarFacts
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferEComplete.SimpTenvInvC
public import Flapjack.Compiler.Inference.InferEComplete.CompletionHelpers
public import Flapjack.Compiler.Inference.InferEComplete.DbSubst
public import Flapjack.Compiler.Inference.InferEComplete.PatternComplete
public import Flapjack.Compiler.Inference.InferEComplete.PesComplete
public import Flapjack.Compiler.Inference.InferEComplete.ExpressionComplete
public import Flapjack.Compiler.Inference.TypeEDeterm.PairComplete
public import Flapjack.Compiler.Inference.TypeEDeterm.Determinism
public import Flapjack.Compiler.Inference.TypeEDeterm.FunsComplete
public import Flapjack.Compiler.Inference.InferProps.DeclCheck
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.GeneraliseComplete
public import Flapjack.Compiler.Inference.InferProps.GeneraliseSubst
public import Flapjack.Compiler.Inference.InferProps.GeneraliseSubst.Exist
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.InferProps.UnifyCheck
public import Flapjack.Compiler.Inference.InferProps.InferSubstWalkstar
public import Flapjack.Compiler.Inference.InferProps.SuccessEqns
public import Flapjack.Compiler.Inference.InferProps.LetrecEnv
public import Flapjack.Compiler.Inference.InferProps.Extend
public import Flapjack.Compiler.Inference.InferProps.Lift
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.Compiler.Inference.EnvRel.Extend
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.CheckVars
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.LetrecEnv
public import Flapjack.Compiler.Inference.TypeDCanon
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.DeclTypingTenvOk
public import Flapjack.TypeSysProps.DeclTyping

@[expose] public section

/-! Declaration-level soundness for `inferSoundScript.sml`:

`infer_d_sound` from the imported source agents, surrounded by the typed source
statement captured as `infer_d_sound_typed` in `infer_sound_probe.out`. -/
namespace Flapjack.Compiler.Inference.InferSound

open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.Infer.Substitution
  Flapjack.Compiler.Inference.InferEComplete
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferESound
  Flapjack.Compiler.Inference.InferProps.Generalise
  Flapjack.Compiler.Inference.TypeEDeterm
  Flapjack.Compiler.Inference.Unify
  Flapjack.TypeSysProps
  Flapjack.TypeSoundInvariants
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

private theorem ienvOk_of_false {n : Nat} {ienv : Env}
    (h : ienvOk (fun _ => False) ienv) : ienvOk (fun k => k < n) ienv := by
  unfold ienvOk at h ⊢
  rcases h with ⟨hval, hctor, habbrev⟩
  refine ⟨?_, hctor, habbrev⟩
  unfold Infer.ienvValOk Flapjack.NamespaceHOL.nsAll at hval ⊢
  intro id value found
  exact checkTMore5.1 value.2 (fun _ => False) value.1 (hval id value found)
    (fun k => k < n) (fun v hv => hv.elim)

private theorem checkS_initInferState_lt (st : InferState) (n : Nat) :
    checkS 0 (fun k => k < n) (initInferState st).subst := by
  simp only [initInferState]
  intro uv hlook
  simp [HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty] at hlook

private theorem checkS_initInferState (st : InferState) :
    checkS 0 (fun k => k < (initInferState st).nextUvar) (initInferState st).subst := by
  simpa [initInferState] using checkS_initInferState_lt st 0

private theorem setIds_eq_false_of_eq {a b : Nat} (h : a = b) :
    setIds a b = (fun _ : Nat => False) := by
  subst b
  apply Set.ext
  intro m
  change (a ≤ m ∧ m < a) ↔ False
  constructor
  · rintro ⟨h1, h2⟩
    omega
  · intro h
    exact h.elim

private theorem map_eq_imp_forall_mem {α β : Type} {xs : List α} {f g : α → β}
    (h : xs.map f = xs.map g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

private theorem every2_map_map {α β γ : Type} {rel : β → γ → Prop}
    (l : List α) {f : α → β} {g : α → γ}
    (h : ∀ a ∈ l, rel (f a) (g a)) : every2 rel (l.map f) (l.map g) := by
  induction l with
  | nil => exact every2.nil
  | cons a rest ih =>
    exact every2.cons (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem zipWith_eq_map_zip {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β),
      List.zipWith f xs ys = (xs.zip ys).map (fun p => f p.1 p.2) := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    rfl
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons,
        List.cons.injEq, true_and]
      exact ih ys

private theorem mem_range_map_add (a n m : Nat) :
    m ∈ (List.range n).map (fun i => a + i) ↔ a ≤ m ∧ m < a + n := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨m - a, by omega, by omega⟩

private theorem nodup_range_map_add (a n : Nat) :
    ((List.range n).map (fun i => a + i)).Nodup :=
  List.nodup_range.map (fun x y h => by omega)

private theorem envRelModel_ienvToTenv (ienv : Env)
    (h : ienvOk (fun _ => False) ienv) : envRelModel (ienvToTenv ienv) ienv := by
  have h' := envRelIenvToTenv ienv h
  simpa [envRelModel, ienvToTenv, ienvToTenvModel] using h'

private theorem checkFreevarsMapVarLocal (tvs : List MlString) (id : Nat) :
    checkFreevars 0 tvs (.app (tvs.map SemanticT.var) id) = true := by
  have hlist : checkFreevarsList 0 tvs (tvs.map SemanticT.var) = true := by
    rw [Flapjack.TypeSysProps.checkFreevarsListEqAll, List.all_eq_true]
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨v, hv, rfl⟩
    simpa [checkFreevars] using List.contains_iff_mem.mpr hv
  simpa [checkFreevars] using hlist

private theorem applySubstListSuccessLocal {α : Type} (ts : List InferT)
    (s : InferState) (v : List InferT) (s' : InferState) :
    (Flapjack.Compiler.Inference.Infer.Operations.applySubstList (error := α) ts s =
        (.success v, s')) ↔
      s' = s ∧ v = ts.map (tWalkstar s.subst) := by
  simp only [Flapjack.Compiler.Inference.Infer.Operations.applySubstList,
    Flapjack.Translator.Monadic.MonadBase.bind,
    Flapjack.Translator.Monadic.MonadBase.ret,
    Flapjack.Compiler.Inference.Infer.Operations.read]
  constructor
  · intro h
    simp only [Prod.mk.injEq, Exc.success.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · rintro ⟨hs', hv⟩
    rw [← hv, ← hs']

private theorem checkTDomainLocal {tvBound n : Nat} {s : HolFiniteMapExact Nat InferT}
    {t : InferT} (ht : checkT 0 (fun k => k < n) t)
    (hdom : ∀ k < n, s.lookup k ≠ none) :
    checkT tvBound (fun k => k ∈ s.domain) t := by
  have h1 := checkTMore5.1 t (fun k => k < n) 0 ht (fun k => k ∈ s.domain)
    (fun v hv => by
      change s.lookup v ≠ none
      exact hdom v hv)
  have h2 := checkTMore2.1 t 0 (fun k => k ∈ s.domain) h1 tvBound
  simpa using h2

private theorem finalSubCheckedLocal (numTvs nextUvar : Nat) (orig : InferT)
    (s : HolFiniteMapExact Nat InferT) (ec : List (InferT × InferT))
    (lastSub : HolFiniteMapExact Nat InferT)
    (hsub : subCompletion numTvs nextUvar s ec lastSub)
    (hw : tWfs lastSub)
    (horig : checkT 0 (fun k => k < nextUvar) orig) :
    checkT numTvs (fun _ => False) (tWalkstar lastSub orig) := by
  rcases hsub with ⟨_, hdom, hvalues⟩
  have hchecked : checkT numTvs (fun k => k ∈ lastSub.domain) orig :=
    checkTDomainLocal horig hdom
  have hvals : ∀ uv, uv ∈ lastSub.domain →
      checkT numTvs (fun _ => False) (tWalkstar lastSub (.uvar uv)) := by
    intro uv huv
    exact hvalues uv (by simpa [HolFiniteMapExact.domain] using huv)
  exact checkTWalkstar.1 orig numTvs lastSub ⟨hw, hchecked, hvals⟩

private theorem goodStepLocal {tvs n : Nat} {s s' : HolFiniteMapExact Nat InferT}
    {a b : InferT} (hgood : GoodSubst tvs n s)
    (huni : tUnifyModel s a b = some s')
    (ha : checkT 0 (fun k => k < n) a) (hb : checkT 0 (fun k => k < n) b) :
    GoodSubst tvs n s' := by
  have hw : tWfs s' := tUnifyWfs s a b s' ⟨hgood.1, huni⟩
  have hcs : checkS tvs (fun k => k < n) s' :=
    tUnifyCheckS s tvs (fun k => k < n) a b s'
      ⟨huni, hgood.1, hgood.2, checkTMore2.1 a 0 (fun k => k < n) ha tvs,
        checkTMore2.1 b 0 (fun k => k < n) hb tvs⟩
  exact ⟨hw, hcs⟩

private theorem checkTListMapLocal {α : Type} (l : List α) (f : α → InferT)
    (n : Nat) (uvs : Nat → Prop)
    (h : ∀ a ∈ l, checkT n uvs (f a)) : checkTList n uvs (l.map f) := by
  induction l with
  | nil => exact (checkTList_nil n uvs).mpr trivial
  | cons a rest ih =>
    rw [List.map_cons, checkTList_cons]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

private theorem checkTListMemLocal {n : Nat} {uvs : Nat → Prop} {t : InferT}
    {ts : List InferT} (h : checkTList n uvs ts) (ht : t ∈ ts) :
    checkT n uvs t := by
  induction ts with
  | nil => cases ht
  | cons a rest ih =>
    rw [checkTList_cons] at h
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

private theorem getElem_eq_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) (n : Nat)
    (hi1 : n < l1.length) (hi2 : n < l2.length) :
    l1[n]'hi1 = l2[n]'hi2 := by
  subst l2
  rfl

private theorem mapWalkGetElem {l1 l2 : List InferT}
    {s : HolFiniteMapExact Nat InferT}
    (h : l1.map (tWalkstar s) = l2.map (tWalkstar s)) (n : Nat)
    (hi1 : n < l1.length) (hi2 : n < l2.length) :
    tWalkstar s (l1[n]'hi1) = tWalkstar s (l2[n]'hi2) := by
  have h' := congrArg (fun l => l[n]?) h
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] using h'

private theorem mapZipFst {α β γ : Type} (f : α → γ) (xs : List α) (ys : List β)
    (h : xs.length = ys.length) :
    (xs.zip ys).map (fun p => f p.1) = xs.map f := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons]
      rw [ih ys h]

private theorem mapZipSnd {α β γ : Type} (f : β → γ) (xs : List α) (ys : List β)
    (h : xs.length = ys.length) :
    (xs.zip ys).map (fun p => f p.2) = ys.map f := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons]
      rw [ih ys h]

private theorem zipBindings_mapFst (funs : List (MlString × β × γ))
    (uvars : List InferT) (h : uvars.length = funs.length) :
    ((funs.map Prod.fst).zip uvars).map
        (fun p : MlString × InferT => (p.1, ((0 : Nat), p.2))) =
      List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars := by
  induction funs generalizing uvars with
  | nil =>
    cases uvars with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    cases uvars with
    | nil => simp at h
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons]
      rw [ih us h]

private theorem zipFunsConvertEq {α β γ : Type}
    (funs : List (α × β × γ)) (uvars funsTs : List InferT)
    (s : HolFiniteMapExact Nat InferT)
    (hlen1 : uvars.length = funs.length)
    (hlen2 : funsTs.length = funs.length)
    (hwalk : uvars.map (tWalkstar s) = funsTs.map (tWalkstar s)) :
    List.zipWith (fun entry t => (entry.1, convertT (tWalkstar s t))) funs funsTs =
      convertEnv s ((funs.map Prod.fst).zip uvars) := by
  induction funs generalizing uvars funsTs with
  | nil =>
    cases uvars with
    | nil =>
      cases funsTs with
      | nil => simp [convertEnv]
      | cons _ _ => simp at hlen2
    | cons _ _ => simp at hlen1
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    cases uvars with
    | nil => simp at hlen1
    | cons u us =>
      cases funsTs with
      | nil => simp at hlen2
      | cons t ts =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        simp only [List.map_cons, List.cons.injEq] at hwalk
        rcases hwalk with ⟨hhead, htail⟩
        simp only [List.zipWith_cons_cons, convertEnv, List.map_cons,
          List.zip_cons_cons, List.cons.injEq]
        constructor
        · rw [Prod.mk.injEq]
          exact ⟨rfl, congrArg convertT hhead.symm⟩
        · exact ih us ts hlen1 hlen2 htail

private theorem zipWith_convertFunsOutput {β γ : Type}
    (funs : List (MlString × β × γ)) (numGen : Nat)
    (uvars : List InferT) (lastSub : HolFiniteMapExact Nat InferT) :
    List.zipWith (fun entry (t : InferT) => (entry.1, (numGen, convertT t))) funs
        (uvars.map (tWalkstar lastSub)) =
      tenvAddTvs numGen (convertEnv lastSub
        ((funs.map Prod.fst).zip uvars)) := by
  induction funs generalizing uvars with
  | nil =>
    simp [tenvAddTvs, convertEnv]
  | cons p rest ih =>
    rcases p with ⟨name, arg, body⟩
    cases uvars with
    | nil => simp [tenvAddTvs, convertEnv]
    | cons u us =>
      simp [tenvAddTvs, convertEnv, ih]

private theorem map_zipWith_funs_output {β γ : Type}
    (funs : List (MlString × β × γ)) (numGen : Nat) (us : List InferT) :
    (List.zipWith (fun entry (t : InferT) => (entry.1, (numGen, t))) funs us).map
      (fun p : MlString × (Nat × InferT) =>
        (p.1, (p.2.1, convertT p.2.2))) =
      List.zipWith (fun entry (t : InferT) => (entry.1, (numGen, convertT t))) funs us := by
  induction funs generalizing us with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    cases us with
    | nil => simp
    | cons u us => simp [ih]

private theorem ienvToTenvLetrecOutput {β γ : Type}
    (funs : List (MlString × β × γ)) (numGen : Nat)
    (uvars ts' : List InferT) (lastSub : HolFiniteMapExact Nat InferT)
    (hts : ts' = uvars.map (tWalkstar lastSub)) :
    ienvToTenv
      ({ infV := alistToNs (List.zipWith
          (fun entry t => (entry.1, (numGen, t))) funs ts'),
         infC := nsEmpty, infT := nsEmpty } : Env) =
      ⟨alistToNs (tenvAddTvs numGen (convertEnv lastSub
          ((funs.map Prod.fst).zip uvars))), nsEmpty, nsEmpty⟩ := by
  simp only [ienvToTenv, nsMap_alistToNs, hts]
  rw [map_zipWith_funs_output]
  exact congrArg (fun l => ({ v := alistToNs l, c := nsEmpty, t := nsEmpty } : TypeEnv))
    (zipWith_convertFunsOutput funs numGen uvars lastSub)

private theorem mapSndTenvAddTvsConvertEnv
    (tvs : Nat) (s : HolFiniteMapExact Nat InferT) (bindings : List (MlString × InferT)) :
    (tenvAddTvs tvs (convertEnv s bindings)).map Prod.snd =
      bindings.map (fun entry => (tvs, convertT (tWalkstar s entry.2))) := by
  simp only [tenvAddTvs, convertEnv, List.map_map, Function.comp_def]

private theorem zipConvertList (bindings : PatternBindings) (numTvs : Nat)
    (lastSub : HolFiniteMapExact Nat InferT) :
    (List.zip (bindings.map Prod.fst)
        (((bindings.map Prod.snd).map (tWalkstar lastSub)).map
          (fun t => ((numTvs : Nat), t)))).map
        (fun p : MlString × (Nat × InferT) =>
          (p.1, (p.2.1, convertT p.2.2))) =
      tenvAddTvs numTvs (convertEnv lastSub bindings) := by
  induction bindings with
  | nil => simp [tenvAddTvs, convertEnv]
  | cons entry rest ih =>
    rcases entry with ⟨name, ty⟩
    simp only [tenvAddTvs, convertEnv, List.map_cons, List.zip_cons_cons,
      List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

private theorem ienvToTenvLetOutput (bindings : PatternBindings) (numTvs : Nat)
    (ts' : List InferT) (lastSub : HolFiniteMapExact Nat InferT)
    (hts : ts' = (bindings.map Prod.snd).map (tWalkstar lastSub)) :
    ienvToTenv
      ({ infV := alistToNs (List.zip (bindings.map Prod.fst)
          (ts'.map (fun t => (numTvs, t)))), infC := nsEmpty, infT := nsEmpty } : Env) =
      ⟨alistToNs (tenvAddTvs numTvs (convertEnv lastSub bindings)), nsEmpty, nsEmpty⟩ := by
  simp only [ienvToTenv, nsMap_alistToNs, hts]
  exact congrArg (fun l => ({ v := alistToNs l, c := nsEmpty, t := nsEmpty } : TypeEnv))
    (zipConvertList bindings numTvs lastSub)

mutual
private theorem inferDSoundDecl (d : Dec) (tenv : TypeEnv) (ienv : Env)
    (st1 st2 : InferState) (ienv' : Env)
    (h : inferDeclModel ienv d st1 = (.success ienv', st2) ∧
      envRelModel tenv ienv ∧ Infer.startTypeId ≤ st1.nextId) :
    TypeD true tenv d (setIds st1.nextId st2.nextId) (ienvToTenv ienv') := by
  rcases h with ⟨hrun, hrel, hstart⟩
  cases d with
  | dlet locs p e =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uA, sA, hInit, hrun⟩
    simp only [initState] at hInit
    cases hInit
    rw [bindSuccess] at hrun
    rcases hrun with ⟨n, sB, hNext, hrun⟩
    rw [getNextUvarSuccess] at hNext
    rcases hNext with ⟨hn, hsB⟩
    subst n
    subst sB
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t1, sE, hExp, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨pat, sP, hPat, hrun⟩
    rcases pat with ⟨t2, bindings⟩
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, sD, hDups, hrun⟩
    rw [checkDups_success] at hDups
    rcases hDups with ⟨hsD, hnodupBind⟩
    subst sD
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uC, sC, hCon, hrun⟩
    rw [addConstraintSuccess] at hCon
    rcases hCon with ⟨huC, m, huni, hsC⟩
    subst sC
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts, sT, hApply, hrun⟩
    rw [applySubstListSuccessLocal] at hApply
    rcases hApply with ⟨hsT, hts⟩
    subst sT
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uG, sG, hGuard, hRet⟩
    rw [retSuccess] at hRet
    rcases hRet with ⟨hout, hsRet⟩
    subst ienv'
    have htsApply' : ts = (bindings.map Prod.snd).map (tWalkstar m) := by
      simpa using hts
    have hrelParts := hrel
    unfold envRelModel at hrelParts
    rcases hrelParts with ⟨hiokFalse, htenvOk, hdomMod, hrelSound, hrelComplete⟩
    have hrelSoundEmpty := hrelSound
    unfold envRelSoundModel at hrelSound
    rcases hrelSound with ⟨hinfT, hinfC, _⟩
    have hienvParts := hiokFalse
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, hctor, habbrev⟩
    have hiokInit : ienvOk (fun k => k < (initInferState st1).nextUvar) ienv :=
      ienvOk_of_false (n := (initInferState st1).nextUvar) hiokFalse
    have hvalInit : ienvValOk (fun k => k < (initInferState st1).nextUvar)
        ienv.infV := by
      have hN := hiokInit
      unfold ienvOk at hN
      exact hN.1
    have hctorTenv : tenvCtorOk tenv.c := by
      rw [← hinfC]
      exact hctor
    have habbrevTenv : tenvAbbrevOk tenv.t := by
      rw [← hinfT]
      exact habbrev
    have hExpNext := inferExpNextUvarMono.1 l ienv e (initInferState st1) sE t1 hExp
    have hExpCheckT := inferExpCheckT.1 l ienv e (initInferState st1) sE t1
      ⟨hExp, hvalInit⟩
    have hwInit := tWfs_initInferState st1
    have hcsInit := checkS_initInferState st1
    have hwE := inferExpWfs.1 l ienv e (initInferState st1) sE t1 ⟨hExp, hwInit⟩
    have hcsE := inferExpCheckS.1 l ienv e (initInferState st1) sE t1 0
      ⟨hExp, hwInit, hiokInit, hcsInit⟩
    have hPatNext := inferPatternNextUvarMono.1 l ienv p sE t2 bindings sP hPat
    have hPatCheck := inferPatternCheckT.1 l ienv p sE t2 bindings sP hPat
    have hwP := inferPatternWfs.1 l ienv p sE t2 bindings sP ⟨hwE, hPat⟩
    have hcsP := inferPatternCheckS.1 l ienv p sE t2 bindings sP 0
      ⟨hPat, hwE, hctor, habbrev, hcsE⟩
    have hT1 : checkT 0 (fun k => k < sP.nextUvar) t1 :=
      checkTMore4.1 t1 sE.nextUvar 0 hExpCheckT sP.nextUvar hPatNext
    have hT2 : checkT 0 (fun k => k < sP.nextUvar) t2 := hPatCheck.2
    have hgoodP : GoodSubst 0 sP.nextUvar sP.subst := ⟨hwP, hcsP⟩
    have hgoodM : GoodSubst 0 sP.nextUvar m := goodStepLocal hgoodP huni hT1 hT2
    rw [initInferState_nextUvar] at hGuard ⊢
    generalize hgen :
      generaliseListMap 0 0 HolFiniteMapExact.holEmpty ts = result at hGuard ⊢
    rcases result with ⟨numTvs, sGen, ts'⟩
    rw [guardSuccess] at hGuard
    rcases hGuard with ⟨hguardBool, _, hsG⟩
    have hguardCond : numTvs = 0 ∨ isValue e = true := by
      simpa using hguardBool
    have hst2eq : st2 = { sP with subst := m } := by
      calc st2 = sG := hsRet.symm
        _ = { sP with subst := m } := hsG.symm
    have hgenMap : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
        ((bindings.map Prod.snd).map (tWalkstar m)) = (numTvs, sGen, ts') := by
      rw [← htsApply']
      exact hgen
    have hall : ∀ t ∈ bindings.map Prod.snd,
        checkT 0 (fun k => k < sP.nextUvar) t := by
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨entry, hentry, rfl⟩
      exact hPatCheck.1 entry hentry
    have hGenResult := generaliseComplete (TC_unit := 0) 0 m (bindings.map Prod.snd)
      numTvs sGen ts' sP.nextUvar (fun _ => False)
      ⟨hgenMap, hgoodM.1, hgoodM.2, hall⟩
    obtain ⟨ec1, lastSub, htsOut, hwLast, hsubcomp, _⟩ := hGenResult
    have hsubcomp' : subCompletion numTvs sP.nextUvar m ec1 lastSub := by
      simpa using hsubcomp
    have hcheckFinal : ∀ orig ∈ bindings.map Prod.snd,
        checkT numTvs (fun _ => False) (tWalkstar lastSub orig) := by
      intro orig horig
      exact finalSubCheckedLocal numTvs sP.nextUvar orig m ec1 lastSub hsubcomp' hwLast
        (hall orig horig)
    have hsubUnify : subCompletion numTvs sP.nextUvar sP.subst ((t1, t2) :: ec1)
        lastSub :=
      subCompletionUnify2 t1 t2 sP.subst ec1 m numTvs lastSub sP.nextUvar
        ⟨huni, hsubcomp'⟩
    obtain ⟨csPat, hsubPattern⟩ :=
      subCompletionInferP.1 l ienv p sE t2 bindings sP numTvs
        ((t1, t2) :: ec1) lastSub ⟨hPat, hsubUnify⟩
    have hPatternType : TypeP numTvs tenv p (convertT (tWalkstar lastSub t2))
        (convertEnv lastSub bindings) :=
      inferPSound.1 l ienv p sE t2 tenv bindings sP numTvs
        ((t1, t2) :: ec1) lastSub
        ⟨hPat, hwE, hctorTenv, hinfC, hinfT, habbrevTenv, hsubUnify⟩
    have hwalkM : tWalkstar m t1 = tWalkstar m t2 :=
      tUnifyApply sP.subst m t1 t2 ⟨hwP, huni⟩
    have hwalkEqLast : tWalkstar lastSub t1 = tWalkstar lastSub t2 :=
      subCompletionApply numTvs sP.nextUvar m ec1 lastSub t1 t2
        ⟨hgoodM.1, hwalkM, hsubcomp'⟩
    have hnumBind : Flapjack.TypeSystemHOL.numTvs
        (bindTvar numTvs TenvValExp.empty) = numTvs := by
      simpa [Flapjack.TypeSystemHOL.numTvs] using
        (bindTvar_rewrites.2.1 numTvs TenvValExp.empty)
    have hrelSoundExt : envRelSoundModel HolFiniteMapExact.holEmpty ienv tenv
        (bindTvar numTvs TenvValExp.empty) :=
      envRelSoundExtendTvs HolFiniteMapExact.holEmpty ienv tenv () numTvs
        ⟨tWfsEmpty, hrelSoundEmpty⟩
    have hrelSoundLast : envRelSoundModel lastSub ienv tenv
        (bindTvar numTvs TenvValExp.empty) :=
      envRelESoundEmptyTo lastSub ienv tenv (bindTvar numTvs TenvValExp.empty)
        ⟨hwLast, hiokFalse, hrelSoundExt⟩
    have hExpType1 : TypeE tenv (bindTvar numTvs TenvValExp.empty) e
        (convertT (tWalkstar lastSub t1)) := by
      refine inferESound.1 l ienv e (initInferState st1) sE tenv
        (bindTvar numTvs TenvValExp.empty) t1
        (csPat ++ ((t1, t2) :: ec1)) lastSub ?_
      refine ⟨hExp, hiokInit, hrelSoundLast, hwInit, ?_⟩
      rw [hnumBind]
      exact hsubPattern
    have hExpType : TypeE tenv (bindTvar numTvs TenvValExp.empty) e
        (convertT (tWalkstar lastSub t2)) := by
      simpa [hwalkEqLast] using hExpType1
    have hdistinctPat : (patBindings p).Nodup := by
      have hpb := inferPatternBindings.1 l ienv p sE t2 bindings sP hPat
      rw [hpb]
      exact hnodupBind
    have hnextIdEq : st2.nextId = st1.nextId := by
      have hE := inferExpNextIdConst.1 l ienv e (initInferState st1) sE t1 hExp
      have hP := inferPatternNextIdConst.1 l ienv p sE t2 bindings sP hPat
      rw [hst2eq]
      exact hP.symm.trans (hE.symm.trans rfl)
    have hidsEq : setIds st1.nextId st2.nextId = (fun _ : Nat => False) :=
      setIds_eq_false_of_eq hnextIdEq.symm
    cases hval : isValue e with
    | true =>
      have hOut := ienvToTenvLetOutput bindings numTvs ts' lastSub htsOut
      rw [hidsEq, hOut]
      refine TypeD.value true numTvs tenv p e
        (convertT (tWalkstar lastSub t2)) (convertEnv lastSub bindings) locs
        hval hdistinctPat hPatternType hExpType ?_
      intro _ tvs' bindings' t' hty
      have hrelCompleteBind := envRelCompleteBind ienv tenv tvs' hrelComplete
      obtain ⟨ta, tpA, nbA, stEA, stPA, sUnifyA, csA, s0A,
        hrunEA, hrunPA, huniA, hsubA, hdomA, ht1A, ht2A, hwA, hcheckA, hconvA⟩ :=
        inferPEComplete ienv tenv tvs' p t' bindings' e l st1
          ⟨hiokFalse, hrelCompleteBind, hdistinctPat, hty.1, hty.2⟩
      have hrunEA' := hrunEA
      rw [hExp] at hrunEA'
      simp only [Prod.mk.injEq, Exc.success.injEq] at hrunEA'
      rcases hrunEA' with ⟨hta, hsta⟩
      subst ta
      subst stEA
      have hrunPA' := hrunPA
      rw [hPat] at hrunPA'
      simp only [Prod.mk.injEq, Prod.mk.injEq, Exc.success.injEq] at hrunPA'
      rcases hrunPA' with ⟨⟨htp, hnb⟩, hstp⟩
      subst tpA
      subst nbA
      subst stPA
      have hsUnifyA : sUnifyA = m := by
        have h := huniA
        rw [huni] at h
        exact (Option.some.inj h).symm
      subst sUnifyA
      have hwS0A : tWfs s0A :=
        subCompletionWfs tvs' sP.nextUvar m csA s0A ⟨hwA, hsubA⟩
      have hgroundS0A : ∀ uv, uv ∈ s0A.domain →
          checkT tvs' (fun _ => False) (tWalkstar s0A (.uvar uv)) := by
        intro uv huv
        exact hsubA.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hwalkCheckAlt : ∀ orig ∈ bindings.map Prod.snd,
          checkT 0 (fun x => x ∈ s0A.domain) (tWalkstar m orig) := by
        intro orig horig
        refine tWalkstarCheck m orig 0 (fun v => v ∈ s0A.domain) ?_
        refine ⟨hgoodM.1, ?_, ?_⟩
        · refine checkSMore3 m (fun v => v < sP.nextUvar) 0 hgoodM.2
            (fun v => v ∈ s0A.domain ∨ v ∈ m.domain) ?_
          intro v hv
          refine Or.inl ?_
          rw [hdomA]
          simpa using hv
        · refine checkTMore5.1 orig (fun v => v < sP.nextUvar) 0
            (hall orig horig) (fun v => v ∈ s0A.domain ∨ v ∈ m.domain) ?_
          intro v hv
          refine Or.inl ?_
          rw [hdomA]
          simpa using hv
      have hwalkVarsAlt : ∀ orig ∈ bindings.map Prod.snd,
          ∀ x, tVars (tWalkstar m orig) x → x ∈ s0A.domain := by
        intro orig horig x hx
        have hE := hwalkCheckAlt orig horig
        have hx' : x ∈ Set.ofPred (tVars (tWalkstar m orig)) := by
          simpa only [Set.mem_ofPred_eq] using hx
        have hres := (checkTTVars 0 (fun v => v ∈ s0A.domain)
          (tWalkstar m orig) hE) hx'
        simpa only [Set.mem_ofPred_eq] using hres
      have hpremD : ∀ t ∈ (bindings.map Prod.snd).map (tWalkstar m),
          ∀ x, tVars t x → x ∈ s0A.domain := by
        intro t ht x hx
        rw [List.mem_map] at ht
        rcases ht with ⟨orig, horig, rfl⟩
        exact hwalkVarsAlt orig horig x hx
      have hpremE : ∀ t ∈ (bindings.map Prod.snd).map (tWalkstar m),
          checkT 0 (fun x => x ∈ s0A.domain) t := by
        intro t ht
        rw [List.mem_map] at ht
        rcases ht with ⟨orig, horig, rfl⟩
        exact hwalkCheckAlt orig horig
      have hgenEmpty := generaliseSubstEmpty 0
        ((bindings.map Prod.snd).map (tWalkstar m)) numTvs sGen ts' hgenMap
      obtain ⟨hsGenDom, hsGenRange, _, htsGen⟩ := hgenEmpty
      have hFrangeEmpty : holFrange (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat) ⊆
          {v : Nat | v < 0} := by
        intro v hv
        simp [holFrange, HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hv
      have hEmptyCheck : ∀ x, x ∈ ([] : List InferT) →
          checkT tvs' (fun _ => False) x := by
        intro x hx
        cases hx
      have hEmptyMap : ∀ x,
          x ∈ (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat).domain →
          holEl (holFapply (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat) x)
              ([] : List InferT) = tWalkstar s0A (.uvar x) := by
        intro x hx
        simp [HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hx
      obtain ⟨subst', hsubstLen, hsubstCheck, hsubstMap⟩ :=
        (generaliseSubstExist s0A tvs' ⟨hwS0A, hgroundS0A⟩).2
          ((bindings.map Prod.snd).map (tWalkstar m))
          [] 0 HolFiniteMapExact.empty numTvs sGen ts'
          ⟨rfl, hFrangeEmpty, hEmptyCheck, hpremD, hpremE, hEmptyMap, hgenMap⟩
      have hpureAlt : pureAddConstraints m csA s0A := hsubA.1
      have hsubmapAlt : m.submap s0A :=
        (pureAddConstraintsSuccess m csA s0A ⟨hwA, hpureAlt⟩).1
      have hwalkAltEq : ∀ a, tWalkstar s0A (tWalkstar m a) = tWalkstar s0A a := by
        intro a
        exact (tWalkstarSubmap m s0A a ⟨hsubmapAlt, hwS0A⟩).symm
      have hrangeGen : ∀ k v, sGen.lookup k = some v → v < subst'.length := by
        intro k v hk
        have hmem : k ∈ sGen.domain := by
          change sGen.lookup k ≠ none
          simp [hk]
        obtain ⟨tv, hlook, hlt⟩ := hsGenRange k hmem
        rw [hk] at hlook
        simp only [Option.some.injEq] at hlook
        subst tv
        simpa [hsubstLen] using hlt
      have hEqWalkList : ∀ t ∈ bindings.map Prod.snd,
          tWalkstar lastSub t = inferSubst sGen (tWalkstar m t) := by
        have hlist : (bindings.map Prod.snd).map (tWalkstar lastSub) =
            (bindings.map Prod.snd).map (fun t => inferSubst sGen (tWalkstar m t)) := by
          rw [htsOut.symm, htsGen]
          simp only [List.map_map, Function.comp_def]
        exact map_eq_imp_forall_mem hlist
      have hcheckInferOf : ∀ a, a ∈ bindings.map Prod.snd →
          checkT numTvs (fun _ => False) (inferSubst sGen (tWalkstar m a)) := by
        intro a ha
        have h := hcheckFinal a ha
        rw [hEqWalkList a ha] at h
        exact h
      have hVarEqOf : ∀ a, a ∈ bindings.map Prod.snd →
          ∀ x, tVars (tWalkstar m a) x →
            holEl ((sGen.lookup x).getD 0) subst' = tWalkstar s0A (.uvar x) := by
        intro a ha x hx
        have hxDom : x ∈ sGen.domain := by
          rw [hsGenDom]
          exact ⟨tWalkstar m a, List.mem_map.mpr ⟨a, ha, rfl⟩, hx⟩
        have hlookNb : sGen.lookup x ≠ none := by
          change x ∈ sGen.domain at hxDom
          simpa [HolFiniteMapExact.domain] using hxDom
        have hmap := hsubstMap x hxDom
        simp only [List.nil_append] at hmap
        cases hlk : sGen.lookup x with
        | none => exact absurd hlk hlookNb
        | some v => simpa [holFapply, hlk] using hmap
      have hVarCheckOf : ∀ a, a ∈ bindings.map Prod.snd →
          checkT 0 (fun k => k < sP.nextUvar) (tWalkstar m a) := by
        intro a ha
        have h := hwalkCheckAlt a ha
        have hpred : (fun k => k ∈ s0A.domain) = (fun k => k < sP.nextUvar) := by
          funext k
          simp [hdomA]
        rwa [hpred] at h
      have hVarInGenDomOf : ∀ a, a ∈ bindings.map Prod.snd →
          ∀ x, tVars (tWalkstar m a) x → x ∈ sGen.domain := by
        intro a ha x hx
        rw [hsGenDom]
        exact ⟨tWalkstar m a, List.mem_map.mpr ⟨a, ha, rfl⟩, hx⟩
      rw [← hconvA, mapSndTenvAddTvsConvertEnv tvs' s0A bindings,
        mapSndTenvAddTvsConvertEnv numTvs lastSub bindings]
      refine every2_map_map bindings ?_
      intro entry hentry
      rcases entry with ⟨name, a⟩
      have horr : a ∈ bindings.map Prod.snd :=
        List.mem_map.mpr ⟨(name, a), hentry, rfl⟩
      have hEqWalkA := hEqWalkList a horr
      have hcheckFinalA := hcheckFinal a horr
      have hcheckInferA := hcheckInferOf a horr
      have hdbEq := (inferDeBruijnSubstInferSubstWalkstar sGen subst' ()
        (fun k => k < sP.nextUvar) s0A ⟨hrangeGen, hwS0A⟩).1
        (tWalkstar m a)
        ⟨hVarEqOf a horr, hVarCheckOf a horr, hVarInGenDomOf a horr⟩
      refine ⟨subst'.map convertT, ?_, ?_, ?_, ?_⟩
      · rw [List.length_map]
        exact hsubstLen
      · exact checkTToCheckFreevars numTvs (fun _ => False)
          (tWalkstar lastSub a) hcheckFinalA
      · rw [List.all_eq_true]
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        exact checkTToCheckFreevars tvs' (fun _ => False) y (hsubstCheck y hy)
      · rw [hEqWalkA]
        rw [(deBruijnSubstConvert numTvs subst').1
          (inferSubst sGen (tWalkstar m a)) hcheckInferA]
        rw [hdbEq, hwalkAltEq a]
    | false =>
      have hnumTvsEq : numTvs = 0 := by
        simpa [hval] using hguardCond
      have htsWalkCheck : checkTList 0 (fun k => k < sP.nextUvar)
          ((bindings.map Prod.snd).map (tWalkstar m)) := by
        apply checkTListMapLocal (bindings.map Prod.snd) (tWalkstar m)
        intro orig horig
        refine tWalkstarCheck m orig 0 (fun k => k < sP.nextUvar) ?_
        refine ⟨hgoodM.1, ?_, ?_⟩
        · refine checkSMore3 m (fun k => k < sP.nextUvar) 0 hgoodM.2
            (fun v => v < sP.nextUvar ∨ v ∈ m.domain) ?_
          intro v hv
          exact Or.inl hv
        · refine checkTMore5.1 orig (fun k => k < sP.nextUvar) 0
            (hall orig horig) (fun v => v < sP.nextUvar ∨ v ∈ m.domain) ?_
          intro v hv
          exact Or.inl hv
      have hgen0 : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
          ((bindings.map Prod.snd).map (tWalkstar m)) = (0, sGen, ts') := by
        simpa [hnumTvsEq] using hgenMap
      have hgenNone := generaliseNone.2 ((bindings.map Prod.snd).map (tWalkstar m))
        sGen ts' (fun k => k < sP.nextUvar) ⟨htsWalkCheck, hgen0⟩
      have hwalkClosed : ∀ entry ∈ bindings,
          checkT 0 (fun _ => False) (tWalkstar m entry.2) := by
        intro entry hentry
        have hmem : tWalkstar m entry.2 ∈
            ((bindings.map Prod.snd).map (tWalkstar m)) := by
          exact List.mem_map.mpr ⟨entry.2,
            List.mem_map.mpr ⟨entry, hentry, rfl⟩, rfl⟩
        exact checkTListMemLocal (t := tWalkstar m entry.2) hgenNone.2 hmem
      have hdet : typePeDeterm tenv .empty p e := by
        refine inferETypePEDeterm l ienv p e sE sP t1 t2 bindings m tenv st1 ?_
        exact ⟨hnodupBind, hiokFalse, hrelComplete, hExp, hPat, huni, hwalkClosed⟩
      have hOut := ienvToTenvLetOutput bindings numTvs ts' lastSub htsOut
      rw [hidsEq, hOut, hnumTvsEq]
      refine TypeD.monomorphic true tenv p e
        (convertT (tWalkstar lastSub t2)) (convertEnv lastSub bindings) locs
        (fun _ => ⟨hval, hdet⟩) hdistinctPat ?_ ?_
      · simpa [hnumTvsEq] using hPatternType
      · simpa [hnumTvsEq, bindTvar_zero] using hExpType
  | dletrec locs funs =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    simp only [inferDeclModel] at hrun
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, sD0, hDups, hrun⟩
    rw [checkDups_success] at hDups
    rcases hDups with ⟨hsD0, hnodupFuns⟩
    subst sD0
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uI, sI, hInit, hrun⟩
    simp only [initState] at hInit
    cases hInit
    rw [bindSuccess] at hrun
    rcases hrun with ⟨n, sN, hNext, hrun⟩
    rw [getNextUvarSuccess] at hNext
    rcases hNext with ⟨hn, hsN⟩
    subst n
    subst sN
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uvars, sU, hFresh, hrun⟩
    rw [nFreshUvarSuccess] at hFresh
    rcases hFresh with ⟨huvars, hsU⟩
    subst sU
    rw [bindSuccess] at hrun
    rcases hrun with ⟨envL, sL, hEnvL, hrun⟩
    rw [retSuccess] at hEnvL
    rcases hEnvL with ⟨henvL, hsL⟩
    subst sL
    subst envL
    rw [bindSuccess] at hrun
    rcases hrun with ⟨funsTs, sF, hFuns, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uA, sA, hAdd, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts, sT, hApply, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hsRet⟩
    subst ienv'
    rw [initInferState_nextUvar] at hFuns huvars ⊢
    simp only [Nat.zero_add] at hFuns huvars ⊢
    let stStart : InferState :=
      { nextUvar := funs.length, subst := (initInferState st1).subst,
        nextId := (initInferState st1).nextId }
    let envF : Env :=
      { ienv with infV := nsAppend (alistToNs (List.zipWith
          (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars)) ienv.infV }
    have hrelParts := hrel
    unfold envRelModel at hrelParts
    rcases hrelParts with ⟨hiokFalse, htenvOk, hdomMod, hrelSound, hrelComplete⟩
    have hrelSoundEmpty := hrelSound
    unfold envRelSoundModel at hrelSound
    rcases hrelSound with ⟨hinfT, hinfC, _⟩
    have hienvParts := hiokFalse
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, hctor, habbrev⟩
    have hvalOld : ienvValOk (fun k => k < funs.length) ienv.infV := by
      have hN := ienvOk_of_false (n := funs.length) hiokFalse
      unfold ienvOk at hN
      exact hN.1
    have hvalBind : ienvValOk (fun k => k < funs.length)
        (alistToNs (List.zipWith (fun entry uvar => (entry.1, (0, uvar))) funs uvars) :
          Namespace MlString MlString (Nat × InferT)) := by
      unfold ienvValOk
      rw [← List.map_uncurry_zip_eq_zipWith]
      apply nsAllAlistToNs
      intro entry hentry
      rw [List.mem_map] at hentry
      rcases hentry with ⟨p, hp, rfl⟩
      rcases List.of_mem_zip hp with ⟨_, hp2⟩
      rw [huvars] at hp2
      rw [List.mem_map] at hp2
      rcases hp2 with ⟨k, hk, hku⟩
      rw [List.mem_range] at hk
      dsimp only [Function.uncurry]
      rw [← hku, checkT_uvar]
      exact hk
    have hvalFuns : ienvValOk (fun k => k < funs.length)
        (nsAppend (alistToNs
            (List.zipWith (fun entry uvar => (entry.1, (0, uvar))) funs uvars) :
              Namespace MlString MlString (Nat × InferT))
          ienv.infV) := by
      unfold ienvValOk
      apply nsAll_nsAppend
      exact ⟨by simpa [ienvValOk] using hvalBind,
        by simpa [ienvValOk] using hvalOld⟩
    have hFunsEnvOk : ienvOk (fun k => k < funs.length) envF :=
      ⟨hvalFuns, hctor, habbrev⟩
    have hFunsCheckT := inferExpCheckT.2.2.2 l envF funs stStart sF funsTs
      ⟨hFuns, hvalFuns⟩
    have hwStart : tWfs stStart.subst := by
      simpa [stStart] using tWfs_initInferState st1
    have hwF := inferExpWfs.2.2.2 l envF funs stStart sF funsTs
      ⟨hFuns, hwStart⟩
    have hcsStart : checkS 0 (fun k => k < stStart.nextUvar) stStart.subst := by
      simpa [stStart] using checkS_initInferState_lt st1 funs.length
    have hFunsCheckS := inferExpCheckS.2.2.2 l envF funs stStart sF funsTs 0
      ⟨hFuns, hwStart, hFunsEnvOk, hcsStart⟩
    have hfunLe : funs.length ≤ sF.nextUvar := by
      have h := inferExpNextUvarMono.2.2.2 l envF funs stStart sF funsTs hFuns
      simpa [stStart] using h
    rw [addConstraintsSuccess] at hAdd
    rcases hAdd with ⟨hlenAdd, huA, hnu, hnextIdA, hpure⟩
    have hwA : tWfs sA.subst :=
      pureAddConstraintsWfs sF.subst (uvars.zip funsTs) sA.subst ⟨hpure, hwF⟩
    have hfunLeA : funs.length ≤ sA.nextUvar := by
      rw [← hnu]
      exact hfunLe
    have hallPairs : ∀ p ∈ uvars.zip funsTs,
        checkT 0 (fun k => k < sA.nextUvar) p.1 ∧
          checkT 0 (fun k => k < sA.nextUvar) p.2 := by
      intro p hp
      rcases List.of_mem_zip hp with ⟨hp1, hp2⟩
      constructor
      · rw [huvars] at hp1
        rw [List.mem_map] at hp1
        rcases hp1 with ⟨k, hk, hku⟩
        rw [List.mem_range] at hk
        rw [← hku, checkT_uvar]
        omega
      · have hp2' := hFunsCheckT p.2 hp2
        rw [hnu] at hp2'
        exact hp2'
    have hcsF' := hFunsCheckS
    rw [hnu] at hcsF'
    have hcsA : checkS 0 (fun k => k < sA.nextUvar) sA.subst :=
      pureAddConstraintsCheckS sF.subst 0 sA.nextUvar (uvars.zip funsTs) sA.subst
        ⟨hpure, hwF, hallPairs, hcsF'⟩
    rw [applySubstListSuccessLocal] at hApply
    rcases hApply with ⟨hsT, htsApply⟩
    subst sT
    have hUvarsCheck : ∀ t ∈ uvars,
        checkT 0 (fun k => k < sA.nextUvar) t := by
      intro t ht
      rw [huvars] at ht
      rw [List.mem_map] at ht
      rcases ht with ⟨k, hk, hku⟩
      rw [List.mem_range] at hk
      rw [← hku, checkT_uvar]
      omega
    generalize hgen :
      generaliseListMap 0 0 HolFiniteMapExact.holEmpty ts = result
    rcases result with ⟨numGen, sGen, ts'⟩
    have hgenMap : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
        (uvars.map (tWalkstar sA.subst)) = (numGen, sGen, ts') := by
      rw [← htsApply]
      exact hgen
    have hGenResult := generaliseComplete (TC_unit := 0) 0 sA.subst uvars
      numGen sGen ts' sA.nextUvar (fun _ => False)
      ⟨hgenMap, hwA, hcsA, hUvarsCheck⟩
    obtain ⟨ec1, lastSub, htsOut, hwLast, hsubcomp, _⟩ := hGenResult
    have hsubcomp' : subCompletion numGen sA.nextUvar sA.subst ec1 lastSub := by
      simpa using hsubcomp
    have hcheckFinal : ∀ u ∈ uvars,
        checkT numGen (fun _ => False) (tWalkstar lastSub u) := by
      intro u hu
      exact finalSubCheckedLocal numGen sA.nextUvar u sA.subst ec1 lastSub
        hsubcomp' hwLast (hUvarsCheck u hu)
    have hwalkPairsA : uvars.map (tWalkstar sA.subst) =
        funsTs.map (tWalkstar sA.subst) := by
      have hp := pureAddConstraintsApply sF.subst (uvars.zip funsTs) sA.subst
        ⟨hwF, hpure⟩
      rwa [mapZipFst (fun t => tWalkstar sA.subst t) uvars funsTs hlenAdd,
        mapZipSnd (fun t => tWalkstar sA.subst t) uvars funsTs hlenAdd] at hp
    have hwalkEqLastList : uvars.map (tWalkstar lastSub) =
        funsTs.map (tWalkstar lastSub) :=
      subCompletionApplyList numGen sA.nextUvar sA.subst ec1 lastSub
        uvars funsTs ⟨hwA, hwalkPairsA, hsubcomp'⟩
    have htsFun : ts' = funsTs.map (tWalkstar lastSub) := by
      rw [htsOut, hwalkEqLastList]
    have hUvarsLen : uvars.length = funs.length := by
      rw [huvars]
      simp
    have hlenFunsTs : funsTs.length = funs.length := by
      rw [← hlenAdd, hUvarsLen]
    let zipBindings : List (MlString × InferT) := (funs.map Prod.fst).zip uvars
    let bindingsSem : List (MlString × SemanticT) :=
      convertEnv lastSub zipBindings
    let tenvV : TenvValExp :=
      bindVarList 0 bindingsSem (bindTvar numGen TenvValExp.empty)
    have hmapEnvList : zipBindings.map
        (fun p : MlString × InferT => (p.1, ((0 : Nat), p.2))) =
        List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars :=
      zipBindings_mapFst funs uvars hUvarsLen
    have hzipBindChecked : ∀ p ∈ zipBindings,
        checkT 0 (fun k => k ∈ lastSub.domain) p.2 := by
      intro p hp
      have hp2 := (List.of_mem_zip hp).2
      rw [huvars] at hp2
      rw [List.mem_map] at hp2
      rcases hp2 with ⟨k, hk, hku⟩
      rw [List.mem_range] at hk
      rw [← hku, checkT_uvar]
      change lastSub.lookup k ≠ none
      exact hsubcomp'.2.1 k (by omega)
    have hgroundLast : ∀ uv, uv ∈ lastSub.domain →
        checkT numGen (fun _ => False) (tWalkstar lastSub (.uvar uv)) := by
      intro uv huv
      exact hsubcomp'.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
    have hnumBindTenv : Flapjack.TypeSystemHOL.numTvs
        (bindTvar numGen TenvValExp.empty) = numGen := by
      simpa [Flapjack.TypeSystemHOL.numTvs] using
        (bindTvar_rewrites.2.1 numGen TenvValExp.empty)
    have hnumTenvV : Flapjack.TypeSystemHOL.numTvs tenvV = numGen := by
      have h1 := Flapjack.TypeSysProps.numTvsBindVarList 0 bindingsSem
        (bindTvar numGen TenvValExp.empty)
      exact h1.trans hnumBindTenv
    have hrelSoundLastBind : envRelSoundModel lastSub ienv tenv
        (bindTvar numGen TenvValExp.empty) := by
      have hExt : envRelSoundModel HolFiniteMapExact.holEmpty ienv tenv
          (bindTvar numGen TenvValExp.empty) :=
        envRelSoundExtendTvs HolFiniteMapExact.holEmpty ienv tenv () numGen
          ⟨tWfsEmpty, hrelSoundEmpty⟩
      exact envRelESoundEmptyTo lastSub ienv tenv (bindTvar numGen TenvValExp.empty)
        ⟨hwLast, hiokFalse, hExt⟩
    have hmerge : envRelSoundModel lastSub envF tenv tenvV := by
      have h := envRelSoundMerge0 lastSub ienv zipBindings tenv
        (bindTvar numGen TenvValExp.empty)
        ⟨hwLast, ?_, hzipBindChecked, hrelSoundLastBind⟩
      · simpa [envF, tenvV, bindingsSem, hmapEnvList] using h
      · intro uv huv
        rw [hnumBindTenv]
        exact hgroundLast uv huv
    have hsubFuns : subCompletion (Flapjack.TypeSystemHOL.numTvs tenvV)
        sF.nextUvar sF.subst ((uvars.zip funsTs) ++ ec1) lastSub := by
      have hsubcompNu : subCompletion numGen sF.nextUvar sA.subst ec1 lastSub := by
        have h := hsubcomp'
        rw [← hnu] at h
        exact h
      have hcomb := subCompletionAddConstraints sF.subst (uvars.zip funsTs)
        sA.subst numGen sF.nextUvar lastSub ec1 ⟨hpure, hsubcompNu⟩
      rw [hnumTenvV]
      exact hcomb
    have hiokStart : ienvOk (fun k => k < stStart.nextUvar) envF := by
      simpa [stStart] using hFunsEnvOk
    have hFunsType := inferESound.2.2.2 l envF funs stStart sF tenv tenvV
      ((uvars.zip funsTs) ++ ec1) lastSub funsTs
      ⟨hFuns, hiokStart, hmerge, hwStart, hsubFuns, by simpa using hnodupFuns⟩
    have hBindingsSemEq : funs.zipWith (fun entry t =>
        (entry.1, convertT (tWalkstar lastSub t))) funsTs = bindingsSem :=
      zipFunsConvertEq funs uvars funsTs lastSub hUvarsLen hlenFunsTs hwalkEqLastList
    have hTyped : TypeFuns tenv tenvV funs bindingsSem := by
      rw [← hBindingsSemEq]
      exact hFunsType
    have hnextIdEq : st2.nextId = st1.nextId := by
      have hF := inferExpNextIdConst.2.2.2 l envF funs stStart sF funsTs hFuns
      rw [hsT]
      rw [← hnextIdA]
      simpa [stStart, initInferState] using hF.symm
    have hidsEq : setIds st1.nextId st2.nextId = (fun _ : Nat => False) :=
      setIds_eq_false_of_eq hnextIdEq.symm
    have hOut := ienvToTenvLetrecOutput funs numGen uvars ts' lastSub htsOut
    rw [hidsEq, hOut]
    refine TypeD.recursive true tenv funs bindingsSem numGen locs hTyped ?_
    intro _ tvs' bindings' hty
    obtain ⟨funsTsA, stA, stA', csA, sAlt, hrunA, hnuA, hniA, hpureA,
      hcsAlt, hsubAlt, hdomAlt, hEqBindA⟩ :=
      inferFunsComplete ienv tenv bindings' tvs' funs l st1
        ⟨hiokFalse, htenvOk, hrelComplete, hty⟩
    have hrunA' := hrunA
    rw [← huvars] at hrunA'
    rw [initInferState_nextUvar] at hrunA'
    simp only [Nat.zero_add] at hrunA'
    rw [hFuns] at hrunA'
    simp only [Prod.mk.injEq, Exc.success.injEq] at hrunA'
    rcases hrunA' with ⟨hfunsA, hstateA⟩
    subst funsTsA
    subst stA
    have hpureA' : pureAddConstraints sF.subst (uvars.zip funsTs) stA'.subst := by
      have h := hpureA
      rw [initInferState_nextUvar] at h
      simp only [Nat.zero_add] at h
      rw [← huvars] at h
      exact h
    have hsubstAeq : sA.subst = stA'.subst :=
      pureAddConstraintsFunctional (uvars.zip funsTs) sF.subst sA.subst stA'.subst
        ⟨hwF, hpure, hpureA'⟩
    have hwStA' : tWfs stA'.subst := by
      rw [← hsubstAeq]
      exact hwA
    have hwSAlt : tWfs sAlt :=
      subCompletionWfs tvs' stA'.nextUvar stA'.subst csA sAlt ⟨hwStA', hsubAlt⟩
    have hgroundSAlt : ∀ uv, uv ∈ sAlt.domain →
        checkT tvs' (fun _ => False) (tWalkstar sAlt (.uvar uv)) := by
      intro uv huv
      exact hsubAlt.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
    have hsubmapAltSt : stA'.subst.submap sAlt :=
      (pureAddConstraintsSuccess stA'.subst csA sAlt ⟨hwStA', hsubAlt.1⟩).1
    have hwalkPairsA' : uvars.map (tWalkstar stA'.subst) =
        funsTs.map (tWalkstar stA'.subst) := by
      have h := hwalkPairsA
      rw [hsubstAeq] at h
      exact h
    have hwalkEqAltList : uvars.map (tWalkstar sAlt) =
        funsTs.map (tWalkstar sAlt) :=
      subCompletionApplyList tvs' stA'.nextUvar stA'.subst csA sAlt uvars funsTs
        ⟨hwStA', hwalkPairsA', hsubAlt⟩
    have hgenMapAlt : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
        (uvars.map (tWalkstar stA'.subst)) = (numGen, sGen, funsTs.map (tWalkstar lastSub)) := by
      have h := hgenMap
      rw [hsubstAeq] at h
      rw [htsFun] at h
      exact h
    have hgenEmptyAlt := generaliseSubstEmpty 0
      (uvars.map (tWalkstar stA'.subst)) numGen sGen
      (funsTs.map (tWalkstar lastSub)) hgenMapAlt
    obtain ⟨hsGenDom, hsGenRange, _, htsGenAlt⟩ := hgenEmptyAlt
    have hwalkCheckAltA : ∀ t ∈ uvars.map (tWalkstar stA'.subst),
        checkT 0 (fun x => x ∈ sAlt.domain) t := by
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩
      rw [huvars] at hu
      rw [List.mem_map] at hu
      rcases hu with ⟨k, hk, hku⟩
      rw [List.mem_range] at hk
      rw [← hku]
      have hcheckSUnion : checkS 0
          (fun v => v < stA'.nextUvar ∨ v ∈ stA'.subst.domain) stA'.subst :=
        checkSMore3 stA'.subst (fun v => v < stA'.nextUvar) 0 hcsAlt
          (fun v => v < stA'.nextUvar ∨ v ∈ stA'.subst.domain)
          (fun v hv => Or.inl hv)
      have hboundK : k < stA'.nextUvar := by
        have hle : funs.length ≤ stA'.nextUvar := by
          rw [← hnuA]
          exact hfunLe
        omega
      have hcheckTUnion : checkT 0
          (fun v => v < stA'.nextUvar ∨ v ∈ stA'.subst.domain) (InferT.uvar k) := by
        rw [checkT_uvar]
        exact Or.inl hboundK
      have hcheckBound := tWalkstarCheck stA'.subst (InferT.uvar k) 0
        (fun v => v < stA'.nextUvar) ⟨hwStA', hcheckSUnion, hcheckTUnion⟩
      have hpredAlt : (fun x => x < stA'.nextUvar) =
          (fun x => x ∈ sAlt.domain) := by
        funext x
        rw [hdomAlt]
        simp
      simpa [hpredAlt] using hcheckBound
    have hwalkVarsAltA : ∀ t ∈ uvars.map (tWalkstar stA'.subst),
        ∀ x, tVars t x → x ∈ sAlt.domain := by
      intro t ht x hx
      have hE := hwalkCheckAltA t ht
      have hx' : x ∈ Set.ofPred (tVars t) := by
        simpa only [Set.mem_ofPred_eq] using hx
      have hres := (checkTTVars 0 (fun v => v ∈ sAlt.domain) t hE) hx'
      simpa only [Set.mem_ofPred_eq] using hres
    have hFrangeEmpty : holFrange (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat) ⊆
        {v : Nat | v < 0} := by
      intro v hv
      simp [holFrange, HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hv
    have hEmptyCheck : ∀ x, x ∈ ([] : List InferT) →
        checkT tvs' (fun _ => False) x := by
      intro x hx
      cases hx
    have hEmptyMap : ∀ x,
        x ∈ (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat).domain →
        holEl (holFapply (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat) x)
            ([] : List InferT) = tWalkstar sAlt (.uvar x) := by
      intro x hx
      simp [HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hx
    obtain ⟨subst', hsubstLen, hsubstCheck, hsubstMap⟩ :=
      (generaliseSubstExist sAlt tvs' ⟨hwSAlt, hgroundSAlt⟩).2
        (uvars.map (tWalkstar stA'.subst))
        [] 0 HolFiniteMapExact.empty numGen sGen
        (funsTs.map (tWalkstar lastSub))
        ⟨rfl, hFrangeEmpty, hEmptyCheck, hwalkVarsAltA, hwalkCheckAltA,
          hEmptyMap, hgenMapAlt⟩
    have hrangeGenAlt : ∀ k v, sGen.lookup k = some v → v < subst'.length := by
      intro k v hk
      have hmem : k ∈ sGen.domain := by
        change sGen.lookup k ≠ none
        simp [hk]
      obtain ⟨tv, hlook, hlt⟩ := hsGenRange k hmem
      rw [hk] at hlook
      simp only [Option.some.injEq] at hlook
      subst tv
      simpa [hsubstLen] using hlt
    have hLhsList : (tenvAddTvs tvs' bindings').map Prod.snd =
        funsTs.map (fun t => (tvs', convertT (tWalkstar sAlt t))) := by
      have hmapEq : bindings'.map (fun entry : MlString × SemanticT =>
          (tvs', entry.2)) =
          (bindings'.map Prod.snd).map (fun x => (tvs', x)) := by
        rw [List.map_map]
        rfl
      simp only [tenvAddTvs, List.map_map, Function.comp_def]
      rw [hmapEq, hEqBindA, List.map_map]
      rfl
    have hRhsList : (tenvAddTvs numGen bindingsSem).map Prod.snd =
        funsTs.map (fun t => (numGen, convertT (tWalkstar lastSub t))) := by
      have h1 : bindingsSem.map Prod.snd =
          funsTs.map (fun t => convertT (tWalkstar lastSub t)) := by
        have hz : bindingsSem.map Prod.snd =
            uvars.map (fun t => convertT (tWalkstar lastSub t)) := by
          simp only [bindingsSem, zipBindings, convertEnv, List.map_map,
            Function.comp_def]
          rw [mapZipSnd (fun t => convertT (tWalkstar lastSub t))
            (funs.map Prod.fst) uvars (by simpa [List.length_map] using hUvarsLen.symm)]
        rw [hz]
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map convertT) hwalkEqLastList
      have hmapEq : bindingsSem.map (fun entry : MlString × SemanticT =>
          (numGen, entry.2)) =
          (bindingsSem.map Prod.snd).map (fun x => (numGen, x)) := by
        rw [List.map_map]
        rfl
      simp only [tenvAddTvs, List.map_map, Function.comp_def]
      rw [hmapEq, h1, List.map_map]
      rfl
    rw [hLhsList, hRhsList]
    refine every2_map_map funsTs ?_
    intro t ht
    obtain ⟨n, hn, htn⟩ := List.mem_iff_getElem.mp ht
    rw [← htn]
    have hnFuns : n < funs.length := by
      rw [← hlenFunsTs]
      exact hn
    have hnUVars : n < uvars.length := by
      rw [hUvarsLen]
      exact hnFuns
    have huvarsGet : uvars[n]'hnUVars = InferT.uvar n := by
      have hlen : n < (List.map (fun k => InferT.uvar k)
          (List.range funs.length)).length := by
        simpa [List.length_map, List.length_range] using hnFuns
      have h := getElem_eq_of_eq huvars n hnUVars hlen
      simpa [List.getElem_map, List.getElem_range] using h
    have hwalkLastN : tWalkstar lastSub (uvars[n]'hnUVars) =
        tWalkstar lastSub (funsTs[n]'hn) :=
      mapWalkGetElem hwalkEqLastList n hnUVars hn
    have hwalkLastU : tWalkstar lastSub (InferT.uvar n) =
        tWalkstar lastSub (funsTs[n]'hn) := by
      rw [huvarsGet] at hwalkLastN
      exact hwalkLastN
    have hwalkAltN : tWalkstar sAlt (uvars[n]'hnUVars) =
        tWalkstar sAlt (funsTs[n]'hn) :=
      mapWalkGetElem hwalkEqAltList n hnUVars hn
    have hwalkAltU : tWalkstar sAlt (InferT.uvar n) =
        tWalkstar sAlt (funsTs[n]'hn) := by
      rw [huvarsGet] at hwalkAltN
      exact hwalkAltN
    have hlastT : tWalkstar lastSub (funsTs[n]'hn) =
        inferSubst sGen (tWalkstar stA'.subst (InferT.uvar n)) := by
      have hget := getElem_eq_of_eq htsGenAlt n
        (by simpa [List.length_map] using hn)
        (by simpa [List.length_map] using hnUVars)
      simp only [List.getElem_map, huvarsGet] at hget
      exact hget
    have hEqWalkN : tWalkstar lastSub (InferT.uvar n) =
        inferSubst sGen (tWalkstar stA'.subst (InferT.uvar n)) :=
      hwalkLastU.trans hlastT
    have huMem : InferT.uvar n ∈ uvars := by
      have h := List.getElem_mem hnUVars
      rwa [huvarsGet] at h
    have hcheckFinalU := hcheckFinal (InferT.uvar n) huMem
    have hcheckInferN : checkT numGen (fun _ => False)
        (inferSubst sGen (tWalkstar stA'.subst (InferT.uvar n))) := by
      rw [← hEqWalkN]
      exact hcheckFinalU
    have hcheckImplT : checkT numGen (fun _ => False)
        (tWalkstar lastSub (funsTs[n]'hn)) := by
      rw [hlastT]
      exact hcheckInferN
    have ht0Mem : tWalkstar stA'.subst (InferT.uvar n) ∈
        uvars.map (tWalkstar stA'.subst) :=
      List.mem_map.mpr ⟨InferT.uvar n, huMem, rfl⟩
    have hVarEqN : ∀ x, tVars (tWalkstar stA'.subst (InferT.uvar n)) x →
        holEl ((sGen.lookup x).getD 0) subst' = tWalkstar sAlt (.uvar x) := by
      intro x hx
      have hxDom : x ∈ sGen.domain := by
        rw [hsGenDom]
        exact ⟨tWalkstar stA'.subst (InferT.uvar n), ht0Mem, hx⟩
      have hlookNb : sGen.lookup x ≠ none := by
        change x ∈ sGen.domain at hxDom
        simpa [HolFiniteMapExact.domain] using hxDom
      have hmap := hsubstMap x hxDom
      simp only [List.nil_append] at hmap
      cases hlk : sGen.lookup x with
      | none => exact absurd hlk hlookNb
      | some v => simpa [holFapply, hlk] using hmap
    have hVarCheckN : checkT 0 (fun x => x ∈ sAlt.domain)
        (tWalkstar stA'.subst (InferT.uvar n)) :=
      hwalkCheckAltA _ ht0Mem
    have hVarInGenDomN : ∀ x, tVars (tWalkstar stA'.subst (InferT.uvar n)) x →
        x ∈ sGen.domain := by
      intro x hx
      rw [hsGenDom]
      exact ⟨tWalkstar stA'.subst (InferT.uvar n), ht0Mem, hx⟩
    have hdbEqN := (inferDeBruijnSubstInferSubstWalkstar sGen subst' ()
      (fun x => x ∈ sAlt.domain) sAlt ⟨hrangeGenAlt, hwSAlt⟩).1
      (tWalkstar stA'.subst (InferT.uvar n))
      ⟨hVarEqN, hVarCheckN, hVarInGenDomN⟩
    refine ⟨subst'.map convertT, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map]
      exact hsubstLen
    · exact checkTToCheckFreevars numGen (fun _ => False)
        (tWalkstar lastSub (funsTs[n]'hn)) hcheckImplT
    · rw [List.all_eq_true]
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact checkTToCheckFreevars tvs' (fun _ => False) y (hsubstCheck y hy)
    · have hwalkAltBack : tWalkstar sAlt
          (tWalkstar stA'.subst (InferT.uvar n)) =
          tWalkstar sAlt (funsTs[n]'hn) := by
        have h := (tWalkstarSubmap stA'.subst sAlt (InferT.uvar n)
          ⟨hsubmapAltSt, hwSAlt⟩).symm
        exact h.trans hwalkAltU
      rw [hlastT]
      rw [(deBruijnSubstConvert numGen subst').1
        (inferSubst sGen (tWalkstar stA'.subst (InferT.uvar n))) hcheckInferN]
      rw [hdbEqN, hwalkAltBack]
  | dtype locs tdefs =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨tids, s1, hTids, hrun⟩
    simp only [Flapjack.Compiler.Inference.Infer.HOLState.freshIds] at hTids
    rcases hTids with ⟨rfl, rfl⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ienvT1, s2, hRet1, hrun⟩
    rw [retSuccess] at hRet1
    rcases hRet1 with ⟨hienvT1, hs2⟩
    subst s2
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ienvT2, s3, hRet2, hrun⟩
    rw [retSuccess] at hRet2
    rcases hRet2 with ⟨hienvT2, hs3⟩
    subst s3
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uC, s4, hCheck, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hs4⟩
    subst s4
    subst ienv'
    unfold envRelModel at hrel
    rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
    unfold envRelSoundModel at hrelSound
    rcases hrelSound with ⟨hinfT, hinfC, _⟩
    let ids : List Nat := (List.range tdefs.length).map (fun i => st1.nextId + i)
    let newTypes : TenvAbbrev := alistToNs (List.zipWith
      (fun (entry : List MlString × MlString × List (MlString × List AstT)) (id : Nat) =>
        (entry.2.1, (entry.1, .app (entry.1.map SemanticT.var) id))) tdefs ids)
    have hct : checkCtorTenv ienvT2 tdefs :=
      ((checkTypeDefinitionSuccess _ _ _ _ _ _).1 hCheck).2
    have hnew : newTypes = ienvT1 := hienvT1
    have hct' : checkCtorTenv (nsAppend newTypes tenv.t) tdefs := by
      rw [hnew, ← hinfT, hienvT2]
      exact hct
    have hAbbrevT1 : tenvAbbrevOk ienvT1 := by
      rw [← hienvT1]
      unfold tenvAbbrevOk
      rw [← List.map_uncurry_zip_eq_zipWith]
      apply nsAllAlistToNs
      intro entry hentry
      rw [List.mem_map] at hentry
      rcases hentry with ⟨p, hp, rfl⟩
      dsimp only [Function.uncurry]
      exact checkFreevarsMapVarLocal p.1.1 p.2
    have hAbbrevT2 : tenvAbbrevOk ienvT2 := by
      rw [← hienvT2]
      unfold tenvAbbrevOk
      apply nsAll_nsAppend
      exact ⟨by simpa [tenvAbbrevOk] using hAbbrevT1,
        by
          rw [hinfT]
          simpa [tenvAbbrevOk] using htenvOk.2.2⟩
    have hlen : ids.length = tdefs.length := by
      simp [ids]
    have hst2eq : st2 = { st1 with nextId := st1.nextId + tdefs.length } := by
      have h1 := ((checkTypeDefinitionSuccess _ _ _ _ _ _).1 hCheck).1
      simpa using h1
    have hnext : st2.nextId = st1.nextId + tdefs.length := by
      rw [hst2eq]
    have hidsEq : setIds st1.nextId (st1.nextId + tdefs.length) =
        (fun id : Nat => id ∈ ids) := by
      apply Set.ext
      intro id
      change (st1.nextId ≤ id ∧ id < st1.nextId + tdefs.length) ↔
        id ∈ (List.range tdefs.length).map (fun i => st1.nextId + i)
      rw [mem_range_map_add]
    have hfresh : disjointTypeIds (fun id => id ∈ ids)
        (fun id => id ∈ 6 :: 1 :: primTypeNums) := by
      intro id hid hprim
      have hid' : st1.nextId ≤ id ∧ id < st1.nextId + tdefs.length := by
        have := (mem_range_map_add st1.nextId tdefs.length id).mp hid
        exact this
      have hprim' : id ∈ TlistNum :: TboolNum :: primTypeNums := by
        simpa [TlistNum, TboolNum] using hprim
      have hidlt : id < st1.nextId := by
        have h := startTypeIdPrimTidsCount st1.nextId hstart id hprim'
        simpa [primTids] using h
      omega
    have htypes : newTypes = alistToNs ((tdefs.zip ids).map
        fun ((params, name, _), id) =>
          (name, (params, .app (params.map SemanticT.var) id))) := by
      dsimp only [newTypes]
      rw [zipWith_eq_map_zip]
    have hdistinct : ids.Nodup := nodup_range_map_add _ _
    have hOutput : ienvToTenv
        ⟨nsEmpty, buildCtorTenv ienvT2 tdefs ids, ienvT1⟩ =
        ⟨nsEmpty, buildCtorTenv (nsAppend newTypes tenv.t) tdefs ids, newTypes⟩ := by
      have hienvT2eq : ienvT2 = nsAppend ienvT1 tenv.t := by
        calc ienvT2 = nsAppend ienvT1 ienv.infT := hienvT2.symm
          _ = nsAppend ienvT1 tenv.t := by rw [hinfT]
      rw [hienvT2eq, hnew]
      simp [ienvToTenv, nsMap, nsEmpty]
    rw [hnext, hidsEq, hOutput]
    exact TypeD.datatype true tenv tdefs ids newTypes locs hdistinct hfresh
      hct' hlen htypes
  | dtabbrev locs tvs tn t =>
    simp only [inferDeclModel] at hrun
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, s1, hDups, hrun⟩
    rw [checkDups_success] at hDups
    rcases hDups with ⟨hs1, hdistinct⟩
    subst s1
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t', s2, hT, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hs2⟩
    have hTstate := typeNameCheckSubstState.1 t
      ⟨some locs, ienv.infT⟩
      (fun tv => MlString.concat [ofString "Unbound type variable ", tv,
        ofString " in type abbreviation ", tn]) ienv.infT tvs st1
      (.success t') s2 hT
    have hst2eq : st2 = st1 := hs2.symm.trans hTstate.symm
    unfold envRelModel at hrel
    rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
    unfold envRelSoundModel at hrelSound
    rcases hrelSound with ⟨hinfT, hinfC, _⟩
    rcases typeNameCheckSubstThm.1 t _ _ ienv.infT tvs st1 t' s2 hT with
      ⟨hfree, hnames, ht'⟩
    have hnames' : checkTypeNames tenv.t t = true := by
      rw [← hinfT]
      exact hnames
    have hidseq : setIds st1.nextId st2.nextId = (fun _ : Nat => False) :=
      setIds_eq_false_of_eq (by rw [hst2eq])
    have hEnv : ienvToTenv ienv' =
        ⟨nsEmpty, nsEmpty, nsSing tn (tvs, typeNameSubst tenv.t t)⟩ := by
      rw [← hout]
      simp [ienvToTenv, nsMap, nsEmpty, ht', hinfT]
    rw [hidseq, hEnv]
    exact TypeD.abbreviation true tenv tvs tn t locs hfree hnames' hdistinct
  | dexn locs cn ts =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts', sT, hT, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hsT⟩
    have hTstate := typeNameCheckSubstState.2 ts
      ⟨some locs, ienv.infT⟩
      (fun tv => MlString.concat [ofString "Type variable ", tv,
        ofString " found in declaration of exception ", cn,
        ofString ". Type variables are not allowed in exception declarations."])
      ienv.infT [] st1 (.success ts') sT hT
    have hst2eq : st2 = st1 := hsT.symm.trans hTstate.symm
    unfold envRelModel at hrel
    rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
    unfold envRelSoundModel at hrelSound
    rcases hrelSound with ⟨hinfT, hinfC, _⟩
    rcases typeNameCheckSubstThm.2 ts _ _ ienv.infT [] st1 ts' sT hT with
      ⟨hfree, hnames, hts'⟩
    have hfreeAll : ts.all (checkFreevarsAst []) = true := by
      rw [List.all_eq_true]
      intro t ht
      exact hfree t ht
    have hnamesAll : ts.all (checkTypeNames tenv.t) = true := by
      rw [List.all_eq_true]
      intro t ht
      rw [← hinfT]
      exact hnames t ht
    have hidseq : setIds st1.nextId st2.nextId = (fun _ : Nat => False) :=
      setIds_eq_false_of_eq (by rw [hst2eq])
    have hEnv : ienvToTenv ienv' =
        ⟨nsEmpty, nsSing cn ([], ts.map (typeNameSubst tenv.t), 3), nsEmpty⟩ := by
      rw [← hout]
      simp [ienvToTenv, nsMap, nsEmpty, hts', hinfT, TexnNum]
    rw [hidseq, hEnv]
    exact TypeD.exception true tenv cn ts locs hfreeAll hnamesAll
  | denv n =>
    simp only [inferDeclModel, failwith] at hrun
    cases hrun
  | dmod mn ds =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecls, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hs1⟩
    subst s1
    subst ienv'
    have hds := inferDSoundDecls ds tenv ienv st1 st2 mid ⟨hDecls, hrel, hstart⟩
    rw [ienvToTenvLift]
    exact TypeD.module_ true tenv mn ds (setIds st1.nextId st2.nextId)
      (ienvToTenv mid) hds
  | dlocal lds ds =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hLds, hRest⟩
    have hrelParts := hrel
    unfold envRelModel at hrelParts
    rcases hrelParts with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
    have hLdsType := inferDSoundDecls lds tenv ienv st1 s1 mid
      ⟨hLds, hrel, hstart⟩
    have hmidIok : ienvOk (fun _ => False) mid :=
      inferDeclCheck.2 lds ienv st1 s1 mid ⟨hLds, hiok⟩
    have hmidRel : envRelModel (ienvToTenv mid) mid :=
      envRelModel_ienvToTenv mid hmidIok
    have hExtRel : envRelModel (extendDecTenv (ienvToTenv mid) tenv)
        (extendDecIenv mid ienv) := by
      have hExt := envRelExtend (ienvToTenv mid) mid tenv ienv ⟨hmidRel, hrel⟩
      exact hExt
    have hmids1 : st1.nextId ≤ s1.nextId :=
      inferDeclNextIdMono.2 lds ienv st1 mid s1 hLds
    have hs1s2 : s1.nextId ≤ st2.nextId :=
      inferDeclNextIdMono.2 ds (extendDecIenv mid ienv) s1 ienv' st2 hRest
    have hRestType := inferDSoundDecls ds (extendDecTenv (ienvToTenv mid) tenv)
      (extendDecIenv mid ienv) s1 st2 ienv'
      ⟨hRest, hExtRel, by omega⟩
    have hUnion : setIds st1.nextId st2.nextId =
        unionTypeIds (setIds st1.nextId s1.nextId) (setIds s1.nextId st2.nextId) := by
      rw [setIdsEqUnionEq st1.nextId s1.nextId st2.nextId (setIds s1.nextId st2.nextId)
        ⟨hmids1, hs1s2, rfl⟩]
      rfl
    have hDisjoint : disjointTypeIds (setIds st1.nextId s1.nextId)
        (setIds s1.nextId st2.nextId) := by
      intro id hid1 hid2
      change id ∈ setIds st1.nextId s1.nextId at hid1
      change id ∈ setIds s1.nextId st2.nextId at hid2
      change (st1.nextId ≤ id ∧ id < s1.nextId) at hid1
      change (s1.nextId ≤ id ∧ id < st2.nextId) at hid2
      omega
    rw [hUnion]
    exact TypeD.local_ true tenv lds ds (ienvToTenv mid) (ienvToTenv ienv')
      (setIds st1.nextId s1.nextId) (setIds s1.nextId st2.nextId)
      hLdsType hRestType hDisjoint
termination_by sizeOf d

private theorem inferDSoundDecls (ds : List Dec) (tenv : TypeEnv) (ienv : Env)
    (st1 st2 : InferState) (ienv' : Env)
    (h : inferDeclsModel ienv ds st1 = (.success ienv', st2) ∧
      envRelModel tenv ienv ∧ Infer.startTypeId ≤ st1.nextId) :
    TypeDs true tenv ds (setIds st1.nextId st2.nextId) (ienvToTenv ienv') := by
  rcases h with ⟨hrun, hrel, hstart⟩
  cases ds with
  | nil =>
    simp only [inferDeclsModel] at hrun
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hs1⟩
    subst st2
    subst ienv'
    have hIds := setIds_eq_false_of_eq (rfl : st1.nextId = st1.nextId)
    rw [hIds]
    have hEnv : ienvToTenv emptyEnv = ⟨nsEmpty, nsEmpty, nsEmpty⟩ := by
      simp [ienvToTenv, emptyEnv, nsMap, nsEmpty]
    rw [hEnv]
    exact TypeDs.nil true tenv
  | cons d rest =>
    simp only [inferDeclsModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hD, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨restEnv, s2, hRest, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hs2⟩
    subst s2
    subst ienv'
    have hrelParts := hrel
    unfold envRelModel at hrelParts
    rcases hrelParts with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
    have hDType := inferDSoundDecl d tenv ienv st1 s1 mid ⟨hD, hrel, hstart⟩
    have hmidIok : ienvOk (fun _ => False) mid :=
      inferDeclCheck.1 d ienv st1 s1 mid ⟨hD, hiok⟩
    have hmidRel : envRelModel (ienvToTenv mid) mid :=
      envRelModel_ienvToTenv mid hmidIok
    have hExtRel : envRelModel (extendDecTenv (ienvToTenv mid) tenv)
        (extendDecIenv mid ienv) := by
      have hExt := envRelExtend (ienvToTenv mid) mid tenv ienv ⟨hmidRel, hrel⟩
      exact hExt
    have hle1 : st1.nextId ≤ s1.nextId :=
      inferDeclNextIdMono.1 d ienv st1 mid s1 hD
    have hRestType := inferDSoundDecls rest (extendDecTenv (ienvToTenv mid) tenv)
      (extendDecIenv mid ienv) s1 st2 restEnv
      ⟨hRest, hExtRel, by omega⟩
    have hle2 : s1.nextId ≤ st2.nextId :=
      inferDeclNextIdMono.2 rest (extendDecIenv mid ienv) s1 restEnv st2 hRest
    have hUnion : setIds st1.nextId st2.nextId =
        unionTypeIds (setIds st1.nextId s1.nextId) (setIds s1.nextId st2.nextId) := by
      rw [setIdsEqUnionEq st1.nextId s1.nextId st2.nextId (setIds s1.nextId st2.nextId)
        ⟨hle1, hle2, rfl⟩]
      rfl
    have hDisjoint : disjointTypeIds (setIds st1.nextId s1.nextId)
        (setIds s1.nextId st2.nextId) := by
      intro id hid1 hid2
      change id ∈ setIds st1.nextId s1.nextId at hid1
      change id ∈ setIds s1.nextId st2.nextId at hid2
      change (st1.nextId ≤ id ∧ id < s1.nextId) at hid1
      change (s1.nextId ≤ id ∧ id < st2.nextId) at hid2
      omega
    rw [hUnion, ienvToTenvExtend]
    exact TypeDs.cons true tenv d rest (ienvToTenv mid) (ienvToTenv restEnv)
      (setIds st1.nextId s1.nextId) (setIds s1.nextId st2.nextId)
      hDType hRestType hDisjoint
termination_by sizeOf ds
end

/-- Original `infer_d_sound`: successful declaration inference produces
declarative declaration typing under the inferred type environments and the
allocated type-identifier range. The inference models and walkstar are equal
to HOL's definitions for well-formed substitutions only. Outside t_wfs HOL
leaves t_unify/t_walkstar unspecified and Lean makes a choice. This theorem
has no `t_wfs` premise, as in HOL. Runs of declarations that use the
substitution start from `init_infer_state`, so the substitutions involved are
well formed as a consequence. Length note: HOL is 586 lines from the Theorem
line through QED (136-721). The Lean file totals 1658 lines including private
helpers, witnesses and case proofs (about 2.8x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "infer_d_sound"
  (fmap_as_finite_support_relation := [InferState.subst])]
theorem inferDSound :
    (∀ (d : Dec) (tenv : TypeEnv) (ienv : Env) (st1 st2 : InferState)
      (ienv' : Env),
      inferDeclModel ienv d st1 = (.success ienv', st2) ∧
        envRelModel tenv ienv ∧ Infer.startTypeId ≤ st1.nextId →
      TypeD true tenv d (setIds st1.nextId st2.nextId) (ienvToTenv ienv')) ∧
    ∀ (ds : List Dec) (tenv : TypeEnv) (ienv : Env) (st1 st2 : InferState)
      (ienv' : Env),
      inferDeclsModel ienv ds st1 = (.success ienv', st2) ∧
        envRelModel tenv ienv ∧ Infer.startTypeId ≤ st1.nextId →
      TypeDs true tenv ds (setIds st1.nextId st2.nextId) (ienvToTenv ienv') :=
  ⟨inferDSoundDecl, inferDSoundDecls⟩

end Flapjack.Compiler.Inference.InferSound
