module

public import Flapjack.Compiler.Inference.Infer.Declaration
public import Flapjack.Compiler.Inference.InferProps.InfTidsInferE
public import Flapjack.Compiler.Inference.InferProps.InfTidsInferP
public import Flapjack.Compiler.Inference.InferProps.GeneraliseInfTids
public import Flapjack.Compiler.Inference.InferProps.Generalise
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.Unify
public import Flapjack.Compiler.Inference.InferComplete
public import Flapjack.Compiler.Inference.TypeDCanon.ConstructorBounds
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.Empty
public import Flapjack.NamespaceProps.LiftLookup
public import Flapjack.NamespaceProps.Bind
public import Flapjack.NamespaceProps.Mono

@[expose] public section

/-! Identifier-set preservation for declaration inference. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Generalise
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.InferComplete
  Flapjack.Compiler.Inference.TypeDCanon
  Flapjack.Translator.Monadic.MonadBase

/-- Lifting a namespace preserves the identifier-set environment bound. -/
private theorem infSetTidsIenvLift (mn : MlString) (tids : Nat → Prop)
    (env : Infer.Env) (h : infSetTidsIenv tids env) :
    infSetTidsIenv tids (Infer.liftIenv mn env) := by
  unfold infSetTidsIenv at h
  rcases h with ⟨ht, hc, hv⟩
  unfold Infer.liftIenv infSetTidsIenv
  refine ⟨?_, ?_, ?_⟩
  · rw [nsAll_nsLift]
    simpa using ht
  · rw [nsAll_nsLift]
    simpa using hc
  · rw [nsAll_nsLift]
    simpa using hv

/-- A fresh environment with one inferred-value binding list satisfies the
identifier-set bound. -/
private theorem infSetTidsIenvAlistVOnly {tids : Nat → Prop}
    (l : List (MlString × (Nat × InferT)))
    (hl : ∀ entry ∈ l, infSetTidsSubset tids entry.2.2) :
    infSetTidsIenv tids ⟨alistToNs l, nsEmpty, nsEmpty⟩ := by
  refine ⟨nsAll_nsEmpty _, nsAll_nsEmpty _, ?_⟩
  exact nsAllAlistToNsAny (M := MlString) (N := MlString)
    (V := Nat × InferT)
    (fun _ entry => infSetTidsSubset tids entry.2) l
    (fun entry hentry => hl entry hentry)

/-- A singleton namespace satisfies a predicate exactly at its entry. -/
private theorem nsAllNsSingAny {M N V : Type} [DecidableEq M] [DecidableEq N]
    (R : Ident M N → V → Prop) (name : N) (value : V) :
    nsAll R (nsSing name value) ↔ R (.short name) value := by
  constructor
  · intro all
    apply all (.short name) value
    simp [nsSing, nsLookup]
  · intro holds id result found
    cases id with
    | short key =>
      by_cases same : key = name
      · subst key
        simp [nsSing, nsLookup, List.lookup] at found
        subst result
        exact holds
      · have ne : (key == name) = false := by simp [same]
        simp [nsSing, nsLookup, List.lookup, ne] at found
    | long moduleName rest => simp [nsSing, nsLookup] at found

/-- Converting a bound source type preserves its identifier-set subset proof. -/
private theorem infSetTidsSubsetUnconvert {tids : Nat → Prop} (t : SemanticT)
    (h : setTidsSubset tids t) : infSetTidsSubset tids (unconvertT t) := by
  intro id hid
  rw [infSetTidsUnconvert] at hid
  exact h id hid

/-- Every freshly allocated identifier lies below the widened identifier bound. -/
private theorem memFreshIdsLt (st : InferState) (n : Nat) {id : Nat}
    (hid : id ∈ (List.range n).map (fun i => st.nextId + i)) :
    id < st.nextId + n := by
  rcases List.mem_map.mp hid with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  omega

/-- Arguments built from source type variables carry no inference identifiers. -/
private theorem infSetTidsSubsetUnconvertTVars {tids : Nat → Prop}
    (names : List MlString) :
    ∀ t ∈ unconvertTList (names.map SemanticT.var), infSetTidsSubset tids t := by
  induction names with
  | nil =>
    intro t ht
    simp [unconvertTList] at ht
  | cons n ns ih =>
    intro t ht
    simp only [List.map_cons, unconvertTList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simpa [unconvertT] using infSetTidsSubsetUvar tids (Flapjack.holArb Nat)
    · exact ih t ht

/-- Constructor environments use only existing or newly allocated type IDs. -/
private theorem buildCtorTenvBound {M N P Q : Type} [DecidableEq M] [DecidableEq N]
    (env : TenvAbbrev) (xs : List (P × Q × List (N × List AstT)))
    (ids : List Nat) (tids : Nat → Prop) :
    (primTids true tids ∧
      nsAll (fun _ entry => setTidsSubset (fun id => tids id ∨ id ∈ ids) entry.2) env ∧
      xs.length = ids.length) →
    nsAll (fun _ entry => (∀ t ∈ entry.2.1, setTidsSubset
        (fun id => tids id ∨ id ∈ ids) t) ∧
      (tids entry.2.2 ∨ entry.2.2 ∈ ids))
      (buildCtorTenv (α := M) (β := N) (γ := P) (δ := Nat) (ε := Q) env xs ids) := by
  induction xs generalizing ids tids with
  | nil =>
    intro ⟨prim, envBound, length⟩
    cases ids with
    | nil =>
      intro name value found
      cases name with
      | short _ => simp [buildCtorTenv, alistToNs, nsLookup] at found
      | long _ _ => simp [buildCtorTenv, alistToNs, nsLookup] at found
    | cons id ids => simp at length
  | cons x xs ih =>
    rcases x with ⟨params, typeName, ctors⟩
    cases ids with
    | nil => simp
    | cons id ids =>
      intro ⟨prim, envBound, length⟩
      simp only [List.length_cons, Nat.succ.injEq] at length
      simp only [buildCtorTenv]
      apply nsAllAppendAny (M := M) (N := N) (V := P × List SemanticT × Nat)
      constructor
      · have prim' : primTids true (fun x => tids x ∨ x = id) := by
          intro x member
          exact ⟨fun _ => rfl, fun _ => Or.inl ((prim x member).2 rfl)⟩
        have envBound' : nsAll (fun _ entry => setTidsSubset
            (fun x => (tids x ∨ x = id) ∨ x ∈ ids) entry.2) env := by
          intro name entry found x member
          have h := envBound name entry found x member
          simpa [List.mem_cons, or_assoc, or_left_comm, or_comm] using h
        have h := ih ids (fun x => tids x ∨ x = id) ⟨prim', envBound', length⟩
        intro name entry found
        have h' := h name entry found
        simpa [List.mem_cons, or_assoc, or_left_comm, or_comm] using h'
      · apply nsAllAlistToNsAny (M := M) (N := N) (V := P × List SemanticT × Nat)
        intro entry member
        simp only [List.mem_reverse, List.mem_map] at member
        obtain ⟨⟨cname, args⟩, mem, rfl⟩ := member
        constructor
        · intro typ htyp
          obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp htyp
          apply setTidsSubsetTypeNameSubst env source
            (fun x => tids x ∨ x ∈ id :: ids)
          constructor
          · intro x h
            exact ⟨fun _ => rfl, fun _ => Or.inl ((prim x h).2 rfl)⟩
          · exact envBound
        · exact Or.inr (by simp)

/-- A list related by equal identifier sets transfers membership bounds. -/
private theorem subsetOfForall2Eq {tids : Nat → Prop} {xs ys : List InferT}
    (h : List.Forall₂ (fun x y => infSetTids x = infSetTids y) xs ys)
    (hx : ∀ x ∈ xs, infSetTidsSubset tids x) :
    ∀ y ∈ ys, infSetTidsSubset tids y := by
  rw [List.forall₂_iff_get] at h
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < xs.length := by
    have hlen := h.1
    omega
  have hrel := h.2 i hi' hi
  intro id hid
  have heq := congrFun hrel id
  have hxid : infSetTids (xs.get ⟨i, hi'⟩) id := by
    rw [heq]
    exact hid
  exact hx (xs.get ⟨i, hi'⟩) (List.getElem_mem hi') id hxid

mutual
private theorem inferDeclModelInfSetTids (ienv : Infer.Env) (d : Dec) :
    ∀ (st1 : InferState) (ienv' : Infer.Env) (st2 : InferState),
      inferDeclModel ienv d st1 = (.success ienv', st2) ∧
      Infer.startTypeId ≤ st1.nextId ∧
      infSetTidsIenv (fun id => id < st1.nextId) ienv →
      infSetTidsIenv (fun id => id < st2.nextId) ienv' := by
  intro st1 ienv' st2 h
  rcases h with ⟨hrun, hstart, hienv⟩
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
    rcases hRet with ⟨hout, hst⟩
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
    rw [guardSuccess] at hGuard
    rcases hGuard with ⟨_, _, hCsG⟩
    have hExpNext := inferExpNextIdConst.1 _ ienv e (initInferState st1) sE t1 hExp
    have hPatNext := inferPatternNextIdConst.1 _ ienv p sE t2 bindings sP hPat
    have hstNext : st2.nextId = st1.nextId := by
      rw [← hst, ← hCsG, ← hPatNext, ← hExpNext]
      rfl
    rw [hstNext]
    have hprim : primTids true (fun id => id < st1.nextId) :=
      startTypeIdPrimTidsCount st1.nextId hstart
    have hwInit : tWfs (initInferState st1).subst := tWfs_initInferState st1
    have hsubInit : infSetTidsSubst (fun id => id < st1.nextId)
        (initInferState st1).subst := by
      rw [initInferState_subst]
      exact infSetTidsSubstEmpty _
    have hExpRes := (inferEInfSetTids (fun id => id < st1.nextId)).1 _ ienv e
      (initInferState st1) t1 sE hExp ⟨hprim, hienv, hsubInit, hwInit⟩
    rcases hExpRes with ⟨ht1, hsubE⟩
    have hwE := inferExpWfs.1 _ ienv e (initInferState st1) sE t1 ⟨hExp, hwInit⟩
    have hPatRes := yieldsInferPatternModelSetTids (fun id => id < st1.nextId)
      _ ienv p sE (t2, bindings) sP hPat ⟨hprim, hienv⟩ ⟨hsubE, hwE⟩
    rcases hPatRes with ⟨⟨ht2, hbindings⟩, hinvP⟩
    rcases hinvP with ⟨hsubP, hwP⟩
    have hSubM : infSetTidsSubst (fun id => id < st1.nextId) m :=
      (tUnifySetTids (fun id => id < st1.nextId)).1 sP.subst t1 t2 hwP m
        ⟨hsubP, ht1, ht2, huni⟩
    have hWfsM : tWfs m := tUnifyWfs sP.subst t1 t2 m ⟨hwP, huni⟩
    have htsEq : ts = (bindings.map Prod.snd).map (tWalkstar m) := by
      simpa using htsApply
    set result := generaliseListMap (initInferState st1).nextUvar 0
      HolFiniteMapExact.holEmpty ts with hgen
    rcases result with ⟨numTvs, sGen, ts'⟩
    have hgenMap : generaliseListMap (initInferState st1).nextUvar 0
        HolFiniteMapExact.holEmpty ts = (numTvs, sGen, ts') := hgen.symm
    have hforall := (generaliseInfSetTids).2 ts (initInferState st1).nextUvar 0
      HolFiniteMapExact.holEmpty numTvs sGen ts' hgenMap
    have htsSub : ∀ x ∈ ts, infSetTidsSubset (fun id => id < st1.nextId) x := by
      intro x hx
      rw [htsEq] at hx
      rcases List.mem_map.mp hx with ⟨orig, horig, rfl⟩
      rcases List.mem_map.mp horig with ⟨entry, hentry, rfl⟩
      exact tWalkstarSetTids m entry.2 (tWalkstar m entry.2)
        (fun id => id < st1.nextId) ⟨hWfsM, hSubM, hbindings entry hentry, rfl⟩
    have hts'Sub : ∀ t ∈ ts', infSetTidsSubset (fun id => id < st1.nextId) t :=
      subsetOfForall2Eq hforall htsSub
    have hZipSub : ∀ entry ∈ List.zip (bindings.map Prod.fst)
        (ts'.map (fun t => (numTvs, t))),
          infSetTidsSubset (fun id => id < st1.nextId) entry.2.2 := by
      intro entry hentry
      have hp2 := (List.of_mem_zip hentry).2
      rw [List.mem_map] at hp2
      rcases hp2 with ⟨t, ht, heq⟩
      have hval : entry.2.2 = t := (congrArg Prod.snd heq).symm
      rw [hval]
      exact hts'Sub t ht
    dsimp only
    exact infSetTidsIenvAlistVOnly _ hZipSub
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
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    rw [addConstraintsSuccess] at hAdd
    rcases hAdd with ⟨_, _, hnuA, hniA, hpure⟩
    rw [applySubstListSuccess] at hApply
    rcases hApply with ⟨hsT, htsApply⟩
    have hstEq : st2 = sA := hst.symm.trans hsT
    subst sT
    rw [initInferState_nextUvar] at hFuns ⊢
    simp only [Nat.zero_add] at hFuns ⊢
    have hFunsEnv : infSetTidsIenv (fun id => id < st1.nextId)
        { ienv with infV := nsAppend (alistToNs (List.zipWith
            (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV } := by
      have huvarsSub : ∀ u ∈ uvars,
          infSetTidsSubset (fun id => id < st1.nextId) u := by
        intro u hu
        rw [huvars] at hu
        rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
        exact infSetTidsSubsetUvar _ _
      have hl : ∀ entry ∈ List.zipWith
          (fun entry uvar => (entry.1, (0, uvar))) funs uvars,
            infSetTidsSubset (fun id => id < st1.nextId) entry.2.2 := by
        intro entry hentry
        obtain ⟨fn, uvar, _, huvar, rfl⟩ :=
          zipWithMember _ funs uvars hentry
        exact huvarsSub uvar huvar
      exact infSetTidsIenvAlistV hienv _ hl
    have hprim : primTids true (fun id => id < st1.nextId) :=
      startTypeIdPrimTidsCount st1.nextId hstart
    have hsub0 : infSetTidsSubst (fun id => id < st1.nextId)
        ({ initInferState st1 with nextUvar := funs.length } : InferState).subst := by
      rw [initInferState_subst]
      exact infSetTidsSubstEmpty _
    have hw0 : tWfs
        ({ initInferState st1 with nextUvar := funs.length } : InferState).subst := by
      simpa using tWfs_initInferState st1
    have hFunsRes := (inferEInfSetTids (fun id => id < st1.nextId)).2.2.2
      _ { ienv with infV := nsAppend (alistToNs (List.zipWith
            (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV }
      funs ({ initInferState st1 with nextUvar := funs.length } : InferState)
      funsTs sF hFuns ⟨hprim, hFunsEnv, hsub0, hw0⟩
    rcases hFunsRes with ⟨hfunsTs, hsubF⟩
    have hwF := inferExpWfs.2.2.2 _
      { ienv with infV := nsAppend (alistToNs (List.zipWith
          (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV }
      funs ({ initInferState st1 with nextUvar := funs.length } : InferState)
      sF funsTs ⟨hFuns, hw0⟩
    have huvarsSub : ∀ u ∈ uvars,
        infSetTidsSubset (fun id => id < st1.nextId) u := by
      intro u hu
      rw [huvars] at hu
      rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
      exact infSetTidsSubsetUvar _ _
    have hpairs : ∀ p ∈ uvars.zip funsTs,
        infSetTidsSubset (fun id => id < st1.nextId) p.1 ∧
        infSetTidsSubset (fun id => id < st1.nextId) p.2 := by
      intro p hp
      exact ⟨huvarsSub p.1 (List.of_mem_zip hp).1,
        hfunsTs p.2 (List.of_mem_zip hp).2⟩
    have hsubA : infSetTidsSubst (fun id => id < st1.nextId) sA.subst :=
      pureAddConstraintsSetTids sF.subst (uvars.zip funsTs) sA.subst
        (fun id => id < st1.nextId)
        ⟨hwF,
          fun t ht => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
            exact (hpairs p hp).1,
          fun t ht => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
            exact (hpairs p hp).2,
          hsubF, hpure⟩
    have hwA : tWfs sA.subst :=
      pureAddConstraintsWfs sF.subst (uvars.zip funsTs) sA.subst ⟨hpure, hwF⟩
    have htsEq : ts = uvars.map (tWalkstar sA.subst) := by
      simpa using htsApply
    set result := generaliseListMap 0 0 HolFiniteMapExact.holEmpty ts with hgen
    rcases result with ⟨numGen, sGen, ts'⟩
    have hgenMap : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
        ts = (numGen, sGen, ts') := hgen.symm
    have hforall := (generaliseInfSetTids).2 ts 0 0 HolFiniteMapExact.holEmpty
      numGen sGen ts' hgenMap
    have htsSub : ∀ x ∈ ts, infSetTidsSubset (fun id => id < st1.nextId) x := by
      intro x hx
      rw [htsEq] at hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact tWalkstarSetTids sA.subst u (tWalkstar sA.subst u)
        (fun id => id < st1.nextId) ⟨hwA, hsubA, huvarsSub u hu, rfl⟩
    have hts'Sub : ∀ t ∈ ts', infSetTidsSubset (fun id => id < st1.nextId) t :=
      subsetOfForall2Eq hforall htsSub
    have hZipSub : ∀ entry ∈ List.zipWith
        (fun entry t => (entry.1, (numGen, t))) funs ts',
          infSetTidsSubset (fun id => id < st1.nextId) entry.2.2 := by
      intro entry hentry
      obtain ⟨fn, t, _, ht, rfl⟩ := zipWithMember _ funs ts' hentry
      exact hts'Sub t ht
    have hstNext : st2.nextId = st1.nextId := by
      have hFunsNext := inferExpNextIdConst.2.2.2 _
        { ienv with infV := nsAppend (alistToNs (List.zipWith
            (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV }
        funs ({ initInferState st1 with nextUvar := funs.length } : InferState)
        sF funsTs hFuns
      rw [hstEq, ← hniA, ← hFunsNext]
      rfl
    rw [hstNext]
    dsimp only
    refine ⟨nsAll_nsEmpty _, nsAll_nsEmpty _, ?_⟩
    exact nsAllAlistToNsAny (M := MlString) (N := MlString)
      (V := Nat × InferT)
      (fun _ entry => infSetTidsSubset (fun id => id < st1.nextId) entry.2) _
      (fun entry hentry => hZipSub entry hentry)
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
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    rw [checkTypeDefinitionSuccess] at hCheck
    rcases hCheck with ⟨hs4, _⟩
    have hstNext : st2.nextId = st1.nextId + tdefs.length := by
      rw [← hst, hs4]
    rw [hstNext]
    have hprim : primTids true (fun id => id < st1.nextId + tdefs.length) :=
      startTypeIdPrimTidsCount _ (by omega)
    let ids := (List.range tdefs.length).map (fun i => st1.nextId + i)
    let newTypes : Namespace MlString MlString (List MlString × SemanticT) :=
      alistToNs (List.zipWith
        (fun (entry : List MlString × MlString × List (MlString × List AstT))
            (id : Nat) =>
          (entry.2.1, (entry.1,
            SemanticT.app (entry.1.map SemanticT.var) id))) tdefs ids)
    have hT1 : nsAll (fun _ entry => infSetTidsSubset
        (fun id => id < st1.nextId + tdefs.length) (unconvertT entry.2))
        newTypes := by
      apply nsAllAlistToNsAny (M := MlString) (N := MlString)
        (V := List MlString × SemanticT)
      intro alentry hentry
      obtain ⟨tdef, id, _, hid, rfl⟩ := zipWithMember _ tdefs ids hentry
      simp only [unconvertT]
      rw [infSetTidsSubsetApp]
      refine ⟨memFreshIdsLt st1 tdefs.length hid, ?_⟩
      intro t ht
      exact infSetTidsSubsetUnconvertTVars
        (tids := fun id => id < st1.nextId + tdefs.length) tdef.1 t ht
    have hT1T : nsAll (fun _ entry => setTidsSubset
        (fun id => id < st1.nextId + tdefs.length ∨ id ∈ ids) entry.2) newTypes := by
      intro key entry found id hid
      have hbefore := hT1 key entry found
      rw [← infSetTidsUnconvert entry.2] at hid
      exact Or.inl (hbefore id hid)
    have hT2T : nsAll (fun _ entry => setTidsSubset
        (fun id => id < st1.nextId + tdefs.length ∨ id ∈ ids) entry.2) ienv.infT := by
      intro key entry found id hid
      have hbefore := (infSetTidsIenvInfT hienv) key entry found id hid
      exact Or.inl (by omega)
    have hT2 : nsAll (fun _ entry => setTidsSubset
        (fun id => id < st1.nextId + tdefs.length ∨ id ∈ ids) entry.2)
        (nsAppend newTypes ienv.infT) :=
      nsAllAppendAny (M := MlString) (N := MlString)
        (V := List MlString × SemanticT) _ _ _
        ⟨hT1T, hT2T⟩
    have hlen : tdefs.length = ids.length := by simp [ids]
    have hctor := buildCtorTenvBound (M := MlString) (N := MlString)
      (P := List MlString) (Q := MlString)
      (nsAppend newTypes ienv.infT) tdefs ids
      (fun id => id < st1.nextId + tdefs.length) ⟨hprim, hT2, hlen⟩
    have hctorInf : nsAll (fun _ (entry : List MlString × List SemanticT × Nat) =>
        (∀ t ∈ entry.2.1, infSetTidsSubset
          (fun id => id < st1.nextId + tdefs.length) (unconvertT t)) ∧
        (fun id => id < st1.nextId + tdefs.length) entry.2.2)
        (buildCtorTenv (α := MlString) (nsAppend newTypes ienv.infT) tdefs ids) := by
      intro key entry found
      rcases hctor key entry found with ⟨hargs, htag⟩
      constructor
      · intro t ht
        refine infSetTidsSubsetUnconvert t ?_
        intro id hid
        rcases hargs t ht id hid with hlt | hmem
        · exact hlt
        · have hmem' : id ∈ (List.range tdefs.length).map
              (fun i => st1.nextId + i) := by simpa [ids] using hmem
          have hlt := memFreshIdsLt st1 tdefs.length hmem'
          omega
      · rcases htag with hlt | hmem
        · exact hlt
        · have hmem' : entry.2.2 ∈ (List.range tdefs.length).map
              (fun i => st1.nextId + i) := by simpa [ids] using hmem
          have hlt := memFreshIdsLt st1 tdefs.length hmem'
          omega
    have hienvT1' : newTypes = ienvT1 := hienvT1
    have hienvT2' : nsAppend newTypes ienv.infT = ienvT2 := by
      rw [hienvT1']
      exact hienvT2
    refine ⟨?_, ?_, nsAll_nsEmpty _⟩
    · rw [← hienvT1']
      exact hT1
    · rw [← hienvT2']
      exact hctorInf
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
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    have hstate : st1 = s2 :=
      typeNameCheckSubstState.1 t _ _ ienv.infT tvs st1 (.success t') s2 hT
    have hstNext : st2.nextId = st1.nextId := by
      rw [← hst, ← hstate]
    rw [hstNext]
    have hprim := startTypeIdPrimTidsCount st1.nextId hstart
    rcases typeNameCheckSubstThm.1 t _ _ ienv.infT tvs st1 t' s2 hT with
      ⟨_, _, ht'⟩
    have hTsub : setTidsSubset (fun id => id < st1.nextId) t' := by
      rw [ht']
      exact setTidsSubsetTypeNameSubst ienv.infT t _ ⟨hprim, infSetTidsIenvInfT hienv⟩
    refine ⟨?_, nsAll_nsEmpty _, nsAll_nsEmpty _⟩
    rw [nsAllNsSingAny]
    exact infSetTidsSubsetUnconvert t' hTsub
  | dexn locs cn ts =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts', s1, hT, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    have hstate : st1 = s1 :=
      typeNameCheckSubstState.2 ts _ _ ienv.infT [] st1 (.success ts') s1 hT
    have hstNext : st2.nextId = st1.nextId := by
      rw [← hst, ← hstate]
    rw [hstNext]
    have hprim := startTypeIdPrimTidsCount st1.nextId hstart
    rcases typeNameCheckSubstThm.2 ts _ _ ienv.infT [] st1 ts' s1 hT with
      ⟨_, _, hts'⟩
    refine ⟨nsAll_nsEmpty _, ?_, nsAll_nsEmpty _⟩
    rw [nsAllNsSingAny]
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [hts'] at ht
      rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
      exact infSetTidsSubsetUnconvert _
        (setTidsSubsetTypeNameSubst ienv.infT orig _ ⟨hprim, infSetTidsIenvInfT hienv⟩)
    · change (fun id => id < st1.nextId) TexnNum
      exact primTidsOfMem hprim (by decide)
  | denv n =>
    simp only [inferDeclModel] at hrun
    rw [failwithSuccess] at hrun
    cases hrun
  | dmod mn ds =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecls, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    have hmid := inferDeclsModelInfSetTids ienv ds st1 mid s1 ⟨hDecls, hstart, hienv⟩
    have hstNext : st2.nextId = s1.nextId := by rw [← hst]
    rw [hstNext]
    exact infSetTidsIenvLift mn _ mid hmid
  | dlocal lds ds =>
    simp only [inferDeclModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecls1, hrun⟩
    have hmid := inferDeclsModelInfSetTids ienv lds st1 mid s1 ⟨hDecls1, hstart, hienv⟩
    have h1le := inferDeclNextIdMono.2 lds ienv st1 mid s1 hDecls1
    have hExt : infSetTidsIenv (fun id => id < s1.nextId) (extendDecIenv mid ienv) :=
      infSetTidsExtendDecIenv s1.nextId mid st1.nextId ienv ⟨hmid, hienv, h1le⟩
    have hstart1 : Infer.startTypeId ≤ s1.nextId := le_trans hstart h1le
    exact inferDeclsModelInfSetTids (extendDecIenv mid ienv) ds s1 ienv' st2
      ⟨hrun, hstart1, hExt⟩
termination_by sizeOf d

private theorem inferDeclsModelInfSetTids (ienv : Infer.Env) (ds : List Dec) :
    ∀ (st1 : InferState) (ienv' : Infer.Env) (st2 : InferState),
      inferDeclsModel ienv ds st1 = (.success ienv', st2) ∧
      Infer.startTypeId ≤ st1.nextId ∧
      infSetTidsIenv (fun id => id < st1.nextId) ienv →
      infSetTidsIenv (fun id => id < st2.nextId) ienv' := by
  intro st1 ienv' st2 h
  rcases h with ⟨hrun, hstart, hienv⟩
  cases ds with
  | nil =>
    simp only [inferDeclsModel] at hrun
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    have hstNext : st2.nextId = st1.nextId := by rw [← hst]
    rw [hstNext]
    exact ⟨nsAll_nsEmpty _, nsAll_nsEmpty _, nsAll_nsEmpty _⟩
  | cons d ds =>
    simp only [inferDeclsModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid, s1, hDecl, hrun⟩
    have hmid := inferDeclModelInfSetTids ienv d st1 mid s1 ⟨hDecl, hstart, hienv⟩
    have h1le := inferDeclNextIdMono.1 d ienv st1 mid s1 hDecl
    have hstart1 : Infer.startTypeId ≤ s1.nextId := le_trans hstart h1le
    have hExt : infSetTidsIenv (fun id => id < s1.nextId) (extendDecIenv mid ienv) :=
      infSetTidsExtendDecIenv s1.nextId mid st1.nextId ienv ⟨hmid, hienv, h1le⟩
    rw [bindSuccess] at hrun
    rcases hrun with ⟨mid2, s2, hDecls, hrun⟩
    rw [retSuccess] at hrun
    rcases hrun with ⟨hout, hst⟩
    subst ienv'
    have hmid2 := inferDeclsModelInfSetTids (extendDecIenv mid ienv) ds s1 mid2 s2
      ⟨hDecls, hstart1, hExt⟩
    have h2le := inferDeclNextIdMono.2 ds (extendDecIenv mid ienv) s1 mid2 s2 hDecls
    have hstNext : st2.nextId = s2.nextId := by rw [← hst]
    rw [hstNext]
    exact infSetTidsExtendDecIenv s2.nextId mid2 s1.nextId mid ⟨hmid2, hmid, h2le⟩
termination_by sizeOf ds
end

/-- Original `infer_d_inf_set_tids`: declaration inference keeps the
type-identifier environment bound. HOL's `count n` is rendered as the
predicate `fun id => id < n`. `infer_d` equals HOL's definition on every input:
it resets the substitution to the empty map before using it, so no ill-formed
substitution reaches `t_unify` or `t_walkstar`.
Length note: HOL is 176 lines from the Theorem line through QED (4027-4202).
The Lean theorem is 20 lines and this file totals 694 lines including helpers
(about 3.9x, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_d_inf_set_tids"]
theorem inferDeclInfSetTids :
    (∀ (d : Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env)
      (st' : InferState),
      inferDeclModel ienv d st = (.success ienv', st') ∧
      Infer.startTypeId ≤ st.nextId ∧
      infSetTidsIenv (fun id => id < st.nextId) ienv →
      infSetTidsIenv (fun id => id < st'.nextId) ienv') ∧
    (∀ (ds : List Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env)
      (st' : InferState),
      inferDeclsModel ienv ds st = (.success ienv', st') ∧
      Infer.startTypeId ≤ st.nextId ∧
      infSetTidsIenv (fun id => id < st.nextId) ienv →
      infSetTidsIenv (fun id => id < st'.nextId) ienv') := by
  constructor
  · intro d ienv st ienv' st' h
    exact inferDeclModelInfSetTids ienv d st ienv' st' h
  · intro ds ienv st ienv' st' h
    exact inferDeclsModelInfSetTids ienv ds st ienv' st' h

end Flapjack.Compiler.Inference.InferProps
