module

public import Flapjack.Compiler.Inference.Infer.Declaration
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.CheckS
public import Flapjack.Compiler.Inference.InferProps.UnifyCheck
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.GeneraliseComplete
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.SuccessEqns
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.LetrecEnv
public import Flapjack.Compiler.Inference.InferProps.Extend
public import Flapjack.Compiler.Inference.InferProps.Lift
public import Flapjack.Compiler.Inference.InferProps.Environment
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.Compiler.Inference.InferProps.TypeDefinitionCheck
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.TypeSysProps.Constructor
public import Flapjack.TypeSysProps.TenvEmpty
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.Append

@[expose] public section

/-! The declaration-environment invariant for source inference. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.TypeSoundInvariants
  Flapjack.Translator.Monadic.MonadBase
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Generalise
  Flapjack.Compiler.Inference.Unify

noncomputable local instance instDecidableEqDeclCheck (α : Type) :
    DecidableEq α := Classical.typeDecidableEq α

/-- The symbolic invariant `ienv_ok {}`. -/
private theorem ienvOk_of_false {n : Nat} {ienv : Env}
    (h : ienvOk (fun _ => False) ienv) : ienvOk (fun k => k < n) ienv := by
  unfold ienvOk at h ⊢
  rcases h with ⟨hval, hctor, habbrev⟩
  refine ⟨?_, hctor, habbrev⟩
  unfold ienvValOk at hval ⊢
  intro id value found
  exact checkTMore5.1 value.2 (fun _ => False) value.1 (hval id value found)
    (fun k => k < n) (fun v hv => hv.elim)

/-- The initial inference state satisfies the checked-substitution invariant at
its own counter. -/
private theorem initInferStateCheck (st : InferState) :
    tWfs (initInferState st).subst ∧
      checkS 0 (fun k => k < (initInferState st).nextUvar)
        (initInferState st).subst := by
  rw [initInferState_nextUvar]
  rcases initInferState_wfs st with ⟨hw, hcs⟩
  refine ⟨hw, ?_⟩
  have hpred : (fun k : Nat => k < 0) = (fun _ => False) := by
    funext k
    apply propext
    simp
  rw [hpred]
  exact hcs

/-- The empty substitution passes the checked-substitution invariant for any
bound. -/
private theorem initInferStateCheckEmpty (st : InferState) (n : Nat) :
    checkS 0 (fun k => k < n) (initInferState st).subst := by
  rw [initInferState_subst]
  intro uv hlook
  simp [Flapjack.HolFiniteMapExact.holEmpty] at hlook

/-- `checkFreevars` accepts the application of the type variables of a type
definition to their own parameter list. -/
private theorem checkFreevarsMapVar (tvs : List MlString) (id : Nat) :
    checkFreevars 0 tvs (.app (tvs.map SemanticT.var) id) = true := by
  have hlist : checkFreevarsList 0 tvs (tvs.map SemanticT.var) = true := by
    rw [Flapjack.TypeSysProps.checkFreevarsListEqAll, List.all_eq_true]
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨v, hv, rfl⟩
    simpa [checkFreevars] using List.contains_iff_mem.mpr hv
  simpa [checkFreevars] using hlist

/-- A successful type unification normalization step preserves the checked
substitution invariant together with well-formedness. -/
private theorem goodStep {tvs n : Nat} {s s' : HolFiniteMapExact Nat InferT}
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

/-- Growing the counter bound preserves the checked-substitution invariant. -/
private theorem goodGrow {tvs n m : Nat} {s : HolFiniteMapExact Nat InferT}
    (hle : n ≤ m) (hgood : GoodSubst tvs n s) : GoodSubst tvs m s :=
  ⟨hgood.1, checkSMore2 s n tvs hgood.2 m hle⟩

/-- Any type checked below the counter is checked against the substitution's
domain, with all de Bruijn variables allowed up to `tvBound`. -/
private theorem checkTDomain {tvBound n : Nat} {s : HolFiniteMapExact Nat InferT}
    {t : InferT} (ht : checkT 0 (fun k => k < n) t)
    (hdom : ∀ k < n, s.lookup k ≠ none) :
    checkT tvBound (fun k => k ∈ s.domain) t := by
  have hpred : ∀ k, k < n → k ∈ s.domain := fun k hk => by
    change s.lookup k ≠ none
    exact hdom k hk
  have h1 := checkTMore5.1 t (fun k => k < n) 0 ht (fun k => k ∈ s.domain)
    (fun v hv => hpred v hv)
  have h2 := checkTMore2.1 t 0 (fun k => k ∈ s.domain) h1 tvBound
  simpa using h2

/-- The final substituted type of an original checked type is checked against
the generalization count using the completed substitution. -/
private theorem finalSubChecked (numTvs nextUvar : Nat) (orig : InferT)
    (s : HolFiniteMapExact Nat InferT) (ec : List (InferT × InferT))
    (lastSub : HolFiniteMapExact Nat InferT)
    (hsub : subCompletion (numTvs + 0) nextUvar s ec lastSub)
    (hw : tWfs lastSub)
    (horig : checkT 0 (fun k => k < nextUvar) orig) :
    checkT numTvs (fun _ => False) (tWalkstar lastSub orig) := by
  rcases hsub with ⟨_, hdom, hvalues⟩
  have hchecked : checkT numTvs (fun k => k ∈ lastSub.domain) orig :=
    checkTDomain horig hdom
  have hvals : ∀ uv, uv ∈ lastSub.domain →
      checkT numTvs (fun _ => False) (tWalkstar lastSub (.uvar uv)) := by
    intro uv huv
    have hlook : lastSub.lookup uv ≠ none := huv
    have hc := hvalues uv hlook
    simpa only [Nat.add_zero] using hc
  exact checkTWalkstar.1 orig numTvs lastSub ⟨hw, hchecked, hvals⟩

/-- The empty value namespace satisfies every `ienvValOk` predicate. -/
private theorem ienvValOk_nsEmpty {M N : Type} (uvars : Nat → Prop) :
    ienvValOk (M := M) (N := N) uvars
      (nsEmpty : Namespace M N (Nat × InferT)) := by
  unfold ienvValOk nsAll
  intro id value found
  cases id with
  | short name => simp [nsEmpty, nsLookup] at found
  | long mn rest => simp [nsEmpty, nsLookup] at found

/-- Success law for the list-substitution operation. -/
private theorem applySubstListSuccess {α : Type} (ts : List InferT)
    (s : InferState) (v : List InferT) (s' : InferState) :
    (Operations.applySubstList (error := α) ts s = (.success v, s')) ↔
      s' = s ∧ v = ts.map (tWalkstar s.subst) := by
  simp only [Operations.applySubstList, Flapjack.Translator.Monadic.MonadBase.bind,
    Flapjack.Translator.Monadic.MonadBase.ret, Operations.read]
  constructor
  · intro h
    simp only [Prod.mk.injEq, Exc.success.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · rintro ⟨hs', hv⟩
    rw [← hv, ← hs']

/-- The output environment of `Dlet` is well formed when every output type has
passed the generalization check. -/
private theorem ienvOkLetOutput (bindings : PatternBindings) (numTvs : Nat)
    (ts' : List InferT) (lastSub : HolFiniteMapExact Nat InferT)
    (hts : ts' = (bindings.map Prod.snd).map (tWalkstar lastSub))
    (hcheck : ∀ orig ∈ bindings.map Prod.snd,
      checkT numTvs (fun _ => False) (tWalkstar lastSub orig)) :
    ienvOk (fun _ => False)
      ({ infV := alistToNs (List.zip (bindings.map Prod.fst)
          (ts'.map (fun t => (numTvs, t)))),
         infC := nsEmpty, infT := nsEmpty } : Env) := by
  refine ⟨?_, Flapjack.TypeSysProps.tenvCtorOk_nsEmpty,
    Flapjack.TypeSysProps.tenvAbbrevOk_nsEmpty⟩
  unfold ienvValOk
  apply nsAllAlistToNs
  intro entry hentry
  rcases entry with ⟨key, value⟩
  rcases List.of_mem_zip hentry with ⟨_, hval⟩
  rw [List.mem_map] at hval
  rcases hval with ⟨t, ht, rfl⟩
  rw [hts] at ht
  rw [List.mem_map] at ht
  rcases ht with ⟨orig, horig, rfl⟩
  exact hcheck orig horig

/-- The output environment of `Dletrec` is well formed when every output type
has passed the generalization check on the fresh function variables. -/
private theorem ienvOkLetrecOutput (funs : List (VarN × VarN × AstHOL.Exp))
    (uvars ts' : List InferT) (numGen : Nat)
    (lastSub : HolFiniteMapExact Nat InferT)
    (hts : ts' = uvars.map (tWalkstar lastSub))
    (hcheck : ∀ u ∈ uvars,
      checkT numGen (fun _ => False) (tWalkstar lastSub u)) :
    ienvOk (fun _ => False)
      ({ infV := alistToNs (List.zipWith
            (fun entry t => (entry.1, (numGen, t))) funs ts'),
         infC := nsEmpty, infT := nsEmpty } : Env) := by
  refine ⟨?_, Flapjack.TypeSysProps.tenvCtorOk_nsEmpty,
    Flapjack.TypeSysProps.tenvAbbrevOk_nsEmpty⟩
  unfold ienvValOk
  rw [← List.map_uncurry_zip_eq_zipWith]
  apply nsAllAlistToNs
  intro entry hentry
  rw [List.mem_map] at hentry
  rcases hentry with ⟨p, hp, rfl⟩
  rcases List.of_mem_zip hp with ⟨_, hp2⟩
  rw [hts] at hp2
  rw [List.mem_map] at hp2
  rcases hp2 with ⟨u, hu, hpu⟩
  dsimp only [Function.uncurry]
  rw [← hpu]
  exact hcheck u hu

mutual
private theorem inferDeclCheckAux (d : Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (st1 st2 : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env)
    (h : inferDeclModel ienv d st1 = (.success ienv', st2) ∧
      ienvOk (fun _ => False) ienv) :
    ienvOk (fun _ => False) ienv' := by
  rcases h with ⟨hrun, hienv⟩
  cases d with
  | dlet locs p e =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨u, sA, hinit, hrun⟩
    simp only [initState] at hinit
    cases hinit
    rw [bindSuccess] at hrun
    rcases hrun with ⟨n, sB, hnext, hrun⟩
    rw [getNextUvarSuccess] at hnext
    rcases hnext with ⟨hn, hsB⟩
    subst n
    subst sB
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t1, sE, hExp, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨pat, sP, hPat, hrun⟩
    rcases pat with ⟨t2, bindings⟩
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, sD, hDups, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uC, sC, hCon, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts, sT, hApply, hrun⟩
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uG, sG, hGuard, hRet⟩
    rw [retSuccess] at hRet
    rcases hRet with ⟨hout, _⟩
    subst ienv'
    rw [checkDups_success] at hDups
    rcases hDups with ⟨hsD, _⟩
    subst sD
    rw [addConstraintSuccess] at hCon
    rcases hCon with ⟨_, m, huni, hsC⟩
    subst sC
    rw [applySubstListSuccess] at hApply
    rcases hApply with ⟨hsT, htsApply⟩
    subst sT
    have hInit := initInferStateCheck st1
    have hwInit : tWfs (initInferState st1).subst := hInit.1
    have hcsInit : checkS 0 (fun k => k < (initInferState st1).nextUvar)
        (initInferState st1).subst := hInit.2
    have hvalInit : ienvValOk (fun k => k < (initInferState st1).nextUvar)
        ienv.infV := by
      have hN := ienvOk_of_false (n := (initInferState st1).nextUvar) hienv
      unfold ienvOk at hN
      exact hN.1
    have hienvParts := hienv
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, hctor, habbrev⟩
    have hExpNext := inferExpNextUvarMono.1 _ ienv e _ _ t1 hExp
    have hExpCheckT := inferExpCheckT.1 _ ienv e _ _ t1 ⟨hExp, hvalInit⟩
    have hwE := inferExpWfs.1 _ ienv e _ _ t1 ⟨hExp, hwInit⟩
    have hcsE := inferExpCheckS.1 _ ienv e _ _ t1 0
      ⟨hExp, hwInit, ienvOk_of_false (n := (initInferState st1).nextUvar) hienv,
        hcsInit⟩
    have hPatNext := inferPatternNextUvarMono.1 _ ienv p _ _ _ _ hPat
    have hPatCheck := inferPatternCheckT.1 _ ienv p _ _ _ _ hPat
    have hwP := inferPatternWfs.1 _ ienv p _ _ _ _ ⟨hwE, hPat⟩
    have hcsP := inferPatternCheckS.1 _ ienv p _ _ _ _ 0
      ⟨hPat, hwE, hctor, habbrev, hcsE⟩
    have hT1 : checkT 0 (fun k => k < sP.nextUvar) t1 :=
      checkTMore4.1 t1 sE.nextUvar 0 hExpCheckT sP.nextUvar hPatNext
    have hT2 : checkT 0 (fun k => k < sP.nextUvar) t2 := hPatCheck.2
    have hgoodP : GoodSubst 0 sP.nextUvar sP.subst := ⟨hwP, hcsP⟩
    have hgoodM : GoodSubst 0 sP.nextUvar m :=
      goodStep hgoodP huni hT1 hT2
    have htsApply' : ts = (bindings.map Prod.snd).map (tWalkstar m) := by
      simpa using htsApply
    rw [initInferState_nextUvar] at hGuard ⊢
    generalize hgen :
      generaliseListMap 0 0 HolFiniteMapExact.holEmpty ts = result
    rcases result with ⟨numTvs, sGen, ts'⟩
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
    have hcheckFinal : ∀ orig ∈ bindings.map Prod.snd,
        checkT numTvs (fun _ => False) (tWalkstar lastSub orig) := by
      intro orig horig
      exact finalSubChecked numTvs sP.nextUvar orig m ec1 lastSub hsubcomp hwLast
        (hall orig horig)
    exact ienvOkLetOutput bindings numTvs ts' lastSub htsOut hcheckFinal
  | dletrec locs funs =>
    simp only [inferDeclModel] at hrun
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, sD0, hDups, hrun⟩
    rw [checkDups_success] at hDups
    rcases hDups with ⟨hsD0, _⟩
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
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    rw [initInferState_nextUvar] at hFuns ⊢
    simp only [Nat.zero_add] at hFuns ⊢
    have hienvParts := hienv
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, hctor, habbrev⟩
    have hvalOld : ienvValOk (fun k => k < funs.length) ienv.infV := by
      have hN := ienvOk_of_false (n := funs.length) hienv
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
      simp only [initInferState_nextUvar, Nat.zero_add] at hp2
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
    have hFunsEnvOk : ienvOk (fun k => k < funs.length)
        { infV := nsAppend (alistToNs
            (List.zipWith (fun entry uvar => (entry.1, (0, uvar))) funs uvars))
            ienv.infV,
          infC := ienv.infC, infT := ienv.infT } :=
      ⟨hvalFuns, hctor, habbrev⟩
    have hFunsCheckT := inferExpCheckT.2.2.2 _ _ funs _ sF funsTs
      ⟨hFuns, hvalFuns⟩
    have hwF := inferExpWfs.2.2.2 _ _ funs _ sF funsTs
      ⟨hFuns, (initInferStateCheck st1).1⟩
    have hcsFresh : checkS 0 (fun k => k < funs.length)
        (initInferState st1).subst := initInferStateCheckEmpty st1 funs.length
    have hcsF := inferExpCheckS.2.2.2 _ _ funs _ sF funsTs 0
      ⟨hFuns, (initInferStateCheck st1).1, hFunsEnvOk, hcsFresh⟩
    have hfunLe : funs.length ≤ sF.nextUvar := by
      simpa using inferExpNextUvarMono.2.2.2 _ _ funs _ sF funsTs hFuns
    rw [addConstraintsSuccess] at hAdd
    rcases hAdd with ⟨_, _, hnu, _, hpure⟩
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
        simp only [initInferState_nextUvar, Nat.zero_add] at hp1
        rw [List.mem_map] at hp1
        rcases hp1 with ⟨k, hk, hku⟩
        rw [List.mem_range] at hk
        rw [← hku, checkT_uvar]
        omega
      · have hp2' := hFunsCheckT p.2 hp2
        rw [hnu] at hp2'
        exact hp2'
    have hcsF' := hcsF
    rw [hnu] at hcsF'
    have hcsA : checkS 0 (fun k => k < sA.nextUvar) sA.subst :=
      pureAddConstraintsCheckS sF.subst 0 sA.nextUvar (uvars.zip funsTs) sA.subst
        ⟨hpure, hwF, hallPairs, hcsF'⟩
    rw [applySubstListSuccess] at hApply
    rcases hApply with ⟨hsT, htsApply⟩
    subst sT
    have hUvarsCheck : ∀ t ∈ uvars,
        checkT 0 (fun k => k < sA.nextUvar) t := by
      intro t ht
      rw [huvars] at ht
      simp only [initInferState_nextUvar, Nat.zero_add] at ht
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
    have hcheckFinal : ∀ u ∈ uvars,
        checkT numGen (fun _ => False) (tWalkstar lastSub u) := by
      intro u hu
      exact finalSubChecked numGen sA.nextUvar u sA.subst ec1 lastSub
        hsubcomp hwLast (hUvarsCheck u hu)
    exact ienvOkLetrecOutput funs uvars ts' numGen lastSub htsOut hcheckFinal
  | dtype locs tdefs =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨tids, s1, hTids, hrun⟩
    simp only [Flapjack.Compiler.Inference.Infer.HOLState.freshIds] at hTids
    cases hTids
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
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    have hienvParts := hienv
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, _, habbrev⟩
    have hAbbrevT1 : tenvAbbrevOk ienvT1 := by
      rw [← hienvT1]
      unfold tenvAbbrevOk
      rw [← List.map_uncurry_zip_eq_zipWith]
      apply nsAllAlistToNs
      intro entry hentry
      rw [List.mem_map] at hentry
      rcases hentry with ⟨p, hp, rfl⟩
      dsimp only [Function.uncurry]
      exact checkFreevarsMapVar p.1.1 p.2
    have hAbbrevT2 : tenvAbbrevOk ienvT2 := by
      rw [← hienvT2]
      unfold tenvAbbrevOk
      apply nsAll_nsAppend
      exact ⟨by simpa [tenvAbbrevOk] using hAbbrevT1,
        by simpa [tenvAbbrevOk] using habbrev⟩
    have hct : checkCtorTenv ienvT2 tdefs :=
      ((checkTypeDefinitionSuccess _ _ _ _ _ _).1 hCheck).2
    have htlen : List.length tdefs =
        (List.map (fun i => st1.nextId + i) (List.range (List.length tdefs))).length := by
      simp
    have hctorOk : tenvCtorOk (buildCtorTenv ienvT2 tdefs
        (List.map (fun i => st1.nextId + i) (List.range (List.length tdefs)))) :=
      Flapjack.TypeSysProps.checkCtorTenvOk (M := MlString) ienvT2 tdefs
        (List.map (fun i => st1.nextId + i) (List.range (List.length tdefs)))
        ⟨htlen, hct, hAbbrevT2⟩
    refine ⟨?_, hctorOk, hAbbrevT1⟩
    exact ienvValOk_nsEmpty _
  | dtabbrev locs tvs tn t =>
    simp only [inferDeclModel] at hrun
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, s1, hDups, hrun⟩
    rw [checkDups_success] at hDups
    rcases hDups with ⟨hs1, _⟩
    subst s1
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t', s2, hT, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    rcases typeNameCheckSubstThm.1 t _ _ ienv.infT tvs _ t' s2 hT with
      ⟨hfree, hnames, ht'⟩
    have hienvParts := hienv
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, _, habbrev⟩
    refine ⟨?_, Flapjack.TypeSysProps.tenvCtorOk_nsEmpty, ?_⟩
    · exact ienvValOk_nsEmpty _
    · unfold tenvAbbrevOk
      rw [nsAllNsSing]
      rw [ht']
      exact Flapjack.TypeSysProps.checkFreevarsTypeNameSubst tvs t 0 ienv.infT
        ⟨habbrev, hnames, hfree⟩
  | dexn locs cn ts =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts', s1, hT, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    rcases typeNameCheckSubstThm.2 ts _ _ ienv.infT [] _ ts' s1 hT with
      ⟨hfree, hnames, hts'⟩
    have hienvParts := hienv
    unfold ienvOk at hienvParts
    rcases hienvParts with ⟨_, _, habbrev⟩
    refine ⟨?_, ?_, Flapjack.TypeSysProps.tenvAbbrevOk_nsEmpty⟩
    · exact ienvValOk_nsEmpty _
    · unfold tenvCtorOk
      rw [nsAllNsSing]
      intro t ht
      rw [hts'] at ht
      rw [List.mem_map] at ht
      rcases ht with ⟨orig, horig, rfl⟩
      exact Flapjack.TypeSysProps.checkFreevarsTypeNameSubst [] orig 0 ienv.infT
        ⟨habbrev, hnames orig horig, hfree orig horig⟩
  | denv n =>
    simp only [inferDeclModel, failwith] at hrun
    cases hrun
  | dmod mn ds =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecls, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    have hmid := inferDeclsCheckAux ds ienv st1 s1 mid ⟨hDecls, hienv⟩
    exact ienvOkLift mn mid (fun _ => False) hmid
  | dlocal lds ds =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecls1, hrun⟩
    have hmid := inferDeclsCheckAux lds ienv st1 s1 mid ⟨hDecls1, hienv⟩
    have hExt : ienvOk (fun _ => False) (extendDecIenv mid ienv) :=
      ienvOkExtendDecIenv mid ienv (fun _ => False) ⟨hmid, hienv⟩
    exact inferDeclsCheckAux ds (extendDecIenv mid ienv) s1 st2 ienv' ⟨hrun, hExt⟩
termination_by sizeOf d

private theorem inferDeclsCheckAux (ds : List Dec)
    (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (st1 st2 : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env)
    (h : inferDeclsModel ienv ds st1 = (.success ienv', st2) ∧
      ienvOk (fun _ => False) ienv) :
    ienvOk (fun _ => False) ienv' := by
  rcases h with ⟨hrun, hienv⟩
  cases ds with
  | nil =>
    simp only [inferDeclsModel] at hrun
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    refine ⟨?_, Flapjack.TypeSysProps.tenvCtorOk_nsEmpty,
      Flapjack.TypeSysProps.tenvAbbrevOk_nsEmpty⟩
    exact ienvValOk_nsEmpty _
  | cons d ds =>
    simp only [inferDeclsModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecl, hrun⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨rest, s2, hDecls, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, _⟩
    subst ienv'
    have hmid := inferDeclCheckAux d ienv st1 s1 mid ⟨hDecl, hienv⟩
    have hExt : ienvOk (fun _ => False) (extendDecIenv mid ienv) :=
      ienvOkExtendDecIenv mid ienv (fun _ => False) ⟨hmid, hienv⟩
    have hrest := inferDeclsCheckAux ds (extendDecIenv mid ienv) s1 s2 rest
      ⟨hDecls, hExt⟩
    exact ienvOkExtendDecIenv rest mid (fun _ => False) ⟨hrest, hmid⟩
termination_by sizeOf ds
end

/-- Original `infer_d_check`: successful declaration inference preserves the
well-formedness invariant `ienv_ok {}` of the inference environment.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.
Length note: HOL is 125 lines from the Theorem line through QED (2968-3092);
the Lean file is 656 lines including the shared helpers and the mutual
structural proof, disclosed in the progress file. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_d_check"]
theorem inferDeclCheck :
    (∀ (d : Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st1 st2 : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env),
      inferDeclModel ienv d st1 = (.success ienv', st2) ∧
        ienvOk (fun _ => False) ienv →
      ienvOk (fun _ => False) ienv') ∧
    ∀ (ds : List Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st1 st2 : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env),
      inferDeclsModel ienv ds st1 = (.success ienv', st2) ∧
        ienvOk (fun _ => False) ienv →
      ienvOk (fun _ => False) ienv' :=
  ⟨inferDeclCheckAux, inferDeclsCheckAux⟩

end Flapjack.Compiler.Inference.InferProps
