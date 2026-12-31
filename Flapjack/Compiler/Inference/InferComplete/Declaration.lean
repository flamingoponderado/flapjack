module

public import Flapjack.Compiler.Inference.InferSound
public import Flapjack.Compiler.Inference.Infer.Declaration
public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.Compiler.Inference.InferESound.Expression
public import Flapjack.Compiler.Inference.InferEComplete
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
public import Flapjack.Compiler.Inference.InferProps.InfTidsInferD
public import Flapjack.Compiler.Inference.EnvRel.Extend
public import Flapjack.Compiler.Inference.EnvRel.Lift
public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.EnvRel.Soundness
public import Flapjack.Compiler.Inference.EnvRel.Approx
public import Flapjack.Compiler.Inference.EnvRel.Instantiation
public import Flapjack.Compiler.Inference.EnvRel.Walkstar
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.CheckVars
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.CheckS
public import Flapjack.Compiler.Inference.TypeDCanon
public import Flapjack.Compiler.Inference.TypeDCanon.BindingTids
public import Flapjack.Compiler.Inference.TypeDCanon.WellFormed
public import Flapjack.Compiler.Inference.TypeDCanon.Declarations
public import Flapjack.Compiler.Inference.InferComplete.CanonInferE
public import Flapjack.Compiler.Inference.InferComplete.Generalise
public import Flapjack.Compiler.Inference.InferComplete.ApLemma
public import Flapjack.NamespaceProps.Bind
public import Flapjack.NamespaceProps.Append
public import Flapjack.NamespaceProps.LiftLookup
public import Flapjack.NamespaceProps.MapLookup
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.DeclTypingTenvOk
public import Flapjack.TypeSysProps.DeclTyping
public import Flapjack.TypeSysProps.Pattern
public import Flapjack.Compiler.Inference.Infer.TypeDefinitions
public import Flapjack.Compiler.Inference.InferProps.TypeDefinitionCheck
public import Flapjack.Compiler.Inference.InferComplete.DeclarationCommon
public import Flapjack.Compiler.Inference.InferComplete.DeclarationLet
public import Flapjack.Compiler.Inference.InferComplete.DeclarationLetrec

@[expose] public section

/-! Declaration inference completeness with canonical type identifiers. -/

namespace Flapjack.Compiler.Inference.InferComplete

open Flapjack Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.TypeSoundInvariants Flapjack.TypeSysProps
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.Infer.Substitution
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Generalise
  Flapjack.Compiler.Inference.InferEComplete
  Flapjack.Compiler.Inference.InferESound
  Flapjack.Compiler.Inference.InferSound
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.TypeEDeterm
  Flapjack.Compiler.Inference.TypeDCanon
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

private theorem inferDCompleteCanonAux :
    (∀ (n : Nat) (env : TypeEnv) (d : Dec) (count : Nat) (out : TypeEnv),
      TypeDCanon n env d count out → declGoal n env d count out) ∧
    (∀ (n : Nat) (env : TypeEnv) (ds : List Dec) (count : Nat) (out : TypeEnv),
      TypeDsCanon n env ds count out → declsGoal n env ds count out) := by
  constructor
  all_goals
    intro n env d ids out typed
    first
    | refine TypeDCanon.rec
        (motive_1 := fun n env d count out _ => declGoal n env d count out)
        (motive_2 := fun n env ds count out _ => declsGoal n env ds count out)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeDsCanon.rec
        (motive_1 := fun n env d count out _ => declGoal n env d count out)
        (motive_2 := fun n env ds count out _ => declsGoal n env ds count out)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    case refine_1 =>
      intro n tvs env p e t bindings loc value distinct pattern expression principal
      exact inferDCompleteCanonLet n tvs env p e t bindings loc value distinct
        pattern expression principal
    case refine_2 =>
      intro n env p e t bindings loc restricted distinct pattern expression ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
      have hnotValue : isValue e = false := restricted.1
      have hdetCanon : typePeDetermCanon n env .empty p e := restricted.2
      have hinfT : ienv.infT = env.t := hrelSound.1
      let l : LocErrInfo := ⟨some loc, ienv.infT⟩
      let out : TypeEnv := ⟨alistToNs (tenvAddTvs 0 bindings), nsEmpty, nsEmpty⟩
      have hrelCompleteBind : envRelCompleteModel HolFiniteMapExact.holEmpty
          ienv env (bindTvar 0 .empty) :=
        envRelCompleteBind ienv env 0 hrelComplete
      have htypeE0 : TypeE env (bindTvar 0 .empty) e t := by
        simpa [bindTvar_zero] using expression
      obtain ⟨tE, tP, newBindings, stE, stP, sUnify, constrsP, s0,
        hrunE, hrunP, hunify, hsubP, hdomP, ht1P, ht1E, hwUnify,
        hcheckNew0, hconvNew⟩ :=
        inferPEComplete ienv env 0 p t bindings e l st1
          ⟨hiok, hrelCompleteBind, distinct, pattern, htypeE0⟩
      have hpatNames := inferPatternBindings.1 l ienv p stE tP newBindings stP hrunP
      have hnewDistinct : (newBindings.map Prod.fst).Nodup := by
        simpa [hpatNames] using distinct
      have hcheckNew : ∀ entry ∈ newBindings,
          checkT 0 (fun _ => False) (tWalkstar sUnify entry.2) :=
        typePeDetermCanonInferE l ienv p e stE stP tE tP newBindings sUnify env st1
          ⟨hnewDistinct, hrelSound, hiok, by simpa [hnext] using hstart,
            by simpa [hnext] using htids, hrunE, hrunP, hunify,
            by simpa [hnext] using hdetCanon⟩
      let sC : InferState := { stP with subst := sUnify }
      let tsInput : List InferT :=
        (newBindings.map Prod.snd).map (tWalkstar sUnify)
      let outIenv : Env :=
        ⟨alistToNs (List.zip (newBindings.map Prod.fst)
            (tsInput.map (fun t => ((0 : Nat), t)))),
          nsEmpty, nsEmpty⟩
      have hdups : checkDups l
          (fun name => MlString.concat [ofString "Duplicate variable ", name,
            ofString " in the left-hand side of a definition"])
          (newBindings.map Prod.fst) stP = (.success (), stP) :=
        (checkDups_success (state := InferState) l
          (fun name => MlString.concat [ofString "Duplicate variable ", name,
            ofString " in the left-hand side of a definition"])
          (newBindings.map Prod.fst) stP () stP).2 ⟨rfl, hnewDistinct⟩
      have hCon : addConstraintModel l tE tP stP = (.success (), sC) :=
        (addConstraintSuccess l tE tP stP sC ()).2 ⟨rfl, sUnify, hunify, rfl⟩
      have hApply : applySubstList (error := Option Locs × MlString)
          (newBindings.map Prod.snd) sC = (.success tsInput, sC) := by
        refine (applySubstListSuccess (ε := Option Locs × MlString)
          (newBindings.map Prod.snd) sC tsInput sC).2 ⟨rfl, ?_⟩
        rfl
      have htsCheck : ∀ x ∈ tsInput, checkT 0 (fun _ => False) x := by
        intro x hx
        simp only [tsInput, List.map_map, Function.comp_def, List.mem_map] at hx
        rcases hx with ⟨entry, hentry, rfl⟩
        exact hcheckNew entry hentry
      have hgen : generaliseListMap 0 0 HolFiniteMapExact.holEmpty tsInput =
          (0, HolFiniteMapExact.holEmpty, tsInput) :=
        generaliseNoUvars.2 tsInput 0 0 HolFiniteMapExact.holEmpty 0 htsCheck
      have hGuard : guard (decide ((0 : Nat) = 0 ∨ isValue e = true)) l
          (ofString "Value restriction violated") sC = (.success (), sC) := by
        have hp : decide ((0 : Nat) = 0 ∨ isValue e = true) = true := by simp
        rw [hp]
        rfl
      have hInit : initState (ε := Option Locs × MlString) st1 =
          (.success (), initInferState st1) := rfl
      have hNext : getNextUvar (ε := Option Locs × MlString) (initInferState st1) =
          (.success 0, initInferState st1) := rfl
      have hrunDlet : inferDeclModel ienv (.dlet loc p e) st1 =
          (.success outIenv, sC) := by
        simp only [inferDeclModel]
        dsimp only [l, sC, outIenv] at *
        rw [bindSuccess]
        refine ⟨(), initInferState st1, hInit, ?_⟩
        rw [bindSuccess]
        refine ⟨0, initInferState st1, hNext, ?_⟩
        rw [bindSuccess]
        refine ⟨tE, stE, hrunE, ?_⟩
        rw [bindSuccess]
        refine ⟨(tP, newBindings), stP, hrunP, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stP, hdups, ?_⟩
        rw [bindSuccess]
        refine ⟨(), sC, hCon, ?_⟩
        rw [bindSuccess]
        refine ⟨tsInput, sC, hApply, ?_⟩
        simp only [hgen]
        have hdec : decide (True ∨ isValue e = true) = true := by simp
        rw [hdec]
        rfl
      have hsubParts := pureAddConstraintsSuccess sUnify constrsP s0 ⟨hwUnify, hsubP.1⟩
      have hsubmap : sUnify.submap s0 := hsubParts.1
      have hcompat : tCompat sUnify s0 := hsubParts.2.2.1
      have hwS0 : tWfs s0 := hsubParts.2.2.2
      have hvalue : ∀ entry ∈ newBindings,
          tWalkstar sUnify entry.2 = unconvertT (convertT (tWalkstar s0 entry.2)) := by
        intro entry hentry
        have hcheckU := hcheckNew entry hentry
        have hcheck0 := hcheckNew0 entry hentry
        have hunconv := checkTEmptyUnconvertConvertId (tWalkstar s0 entry.2) 0 hcheck0
        rw [hunconv]
        have hwalk := tWalkstarSubmap sUnify s0 entry.2 ⟨hsubmap, hwS0⟩
        have hnovars := tWalkstarNoVars 0 (tWalkstar sUnify entry.2) s0
          ⟨hwS0, hcheckU⟩
        exact (hwalk.trans hnovars).symm
      have hOutEq : outIenv = tenvToIenv out := by
        have hright : nsMap (fun entry : Nat × SemanticT => (entry.1, unconvertT entry.2))
            (alistToNs (tenvAddTvs 0 bindings) : TenvVal) =
            (alistToNs (newBindings.map (fun entry =>
              (entry.1, ((0 : Nat), unconvertT (convertT (tWalkstar s0 entry.2)))))) :
                Namespace MlString MlString (Nat × InferT)) := by
          rw [← hconvNew]
          simp only [tenvAddTvs, convertEnv, List.map_map, Function.comp_def,
            nsMap_alistToNs]
        have hleft : (alistToNs (List.zip (newBindings.map Prod.fst)
            (tsInput.map (fun t => ((0 : Nat), t)))) :
              Namespace MlString MlString (Nat × InferT)) =
            (alistToNs (newBindings.map (fun entry =>
              (entry.1, ((0 : Nat), tWalkstar sUnify entry.2)))) :
                Namespace MlString MlString (Nat × InferT)) := by
          congr 1
          simpa only [tsInput, List.map_map, Function.comp_def] using
            zipWalkOutput newBindings sUnify 0
        have hlist : List.map (fun entry : MlString × InferT =>
              (entry.1, ((0 : Nat), tWalkstar sUnify entry.2))) newBindings =
            List.map (fun entry : MlString × InferT =>
              (entry.1, ((0 : Nat), unconvertT (convertT (tWalkstar s0 entry.2)))))
              newBindings := by
          apply List.map_congr_left
          intro entry hentry
          rw [hvalue entry hentry]
        simp only [outIenv, out, tenvToIenv, hleft, hright]
        rw [hlist]
      have hcanon : TypeDCanon n env (.dlet loc p e) 0 out :=
        TypeDCanon.monomorphic n env p e t bindings loc restricted distinct pattern expression
      have htenvOut : tenvOk out :=
        typeDCanonTenvOk.1 n env _ 0 out hcanon htenvOk
      have hrelOut : envRelModel out outIenv := by
        have hti := envRelTenvToIenv out htenvOut
        rw [hOutEq]
        exact hti
      have hstNext : sC.nextId = st1.nextId + 0 := by
        have hExpNext := inferExpNextIdConst.1 l ienv e (initInferState st1) stE tE hrunE
        have hPatNext := inferPatternNextIdConst.1 l ienv p stE tP newBindings stP hrunP
        dsimp only [sC]
        rw [← hPatNext, ← hExpNext]
        rfl
      exact ⟨outIenv, sC, hrelOut, hstNext, hrunDlet⟩
    case refine_3 =>
      intro n env funs bindings tvs loc typed principal
      exact inferDCompleteCanonLetrec n env funs bindings tvs loc typed principal
    case refine_4 =>
      intro n ids env defs newTypes loc bound allocated valid types ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
      have hinfT : ienv.infT = env.t := hrelSound.1
      let l : LocErrInfo := ⟨some loc, ienv.infT⟩
      let idsRun : List Nat := (List.range defs.length).map (fun i => st1.nextId + i)
      let s1 : InferState := { st1 with nextId := st1.nextId + defs.length }
      let ienvT1 : TenvAbbrev := alistToNs (List.zipWith
        (fun (entry : List MlString × MlString × List (MlString × List AstT)) (id : Nat) =>
          (entry.2.1, (entry.1, .app (entry.1.map SemanticT.var) id))) defs idsRun)
      let ienvT2 : TenvAbbrev := nsAppend ienvT1 ienv.infT
      let targetOut : TypeEnv :=
        ⟨nsEmpty, buildCtorTenv (nsAppend newTypes env.t) defs ids, newTypes⟩
      let targetIenv : Env :=
        ⟨nsEmpty, buildCtorTenv (nsAppend newTypes env.t) defs ids, newTypes⟩
      have hidsRun : idsRun = ids := by
        dsimp only [idsRun]
        rw [hnext, allocated]
        simp [Nat.add_comm]
      have hnewTypes : ienvT1 = newTypes := by
        dsimp only [ienvT1]
        rw [zipWith_eq_map_zip, hidsRun, ← types]
      have hienvT2 : ienvT2 = nsAppend newTypes env.t := by
        dsimp only [ienvT2]
        rw [hnewTypes, hinfT]
      have hcheck : checkTypeDefinition l ienvT2 defs s1 = (.success (), s1) :=
        (checkTypeDefinitionSuccess l ienvT2 defs s1 () s1).2
          ⟨rfl, by
            rw [hienvT2]
            exact valid⟩
      have hcanon : TypeDCanon n env (.dtype loc defs) defs.length targetOut :=
        TypeDCanon.datatype n ids env defs newTypes loc bound allocated valid types
      have htenvOut : tenvOk targetOut :=
        typeDCanonTenvOk.1 n env _ defs.length targetOut hcanon htenvOk
      have hrelOut : envRelModel targetOut targetIenv := by
        have hti := envRelTenvToIenv targetOut htenvOut
        have heq : tenvToIenv targetOut = targetIenv := by
          simp [tenvToIenv, nsMap, nsEmpty, targetOut, targetIenv]
        rw [← heq]
        exact hti
      refine ⟨targetIenv, s1, hrelOut, ?_, ?_⟩
      · rfl
      · simp only [inferDeclModel]
        dsimp only [l, idsRun, s1, ienvT1, ienvT2, targetIenv] at hnewTypes hidsRun hienvT2 hcheck ⊢
        simp only [Flapjack.Compiler.Inference.Infer.HOLState.freshIds,
          Flapjack.Translator.Monadic.MonadBase.bind,
          Flapjack.Translator.Monadic.MonadBase.ret,
          Flapjack.Translator.Monadic.MonadBase.ignoreBind]
        rw [hidsRun] at hnewTypes hienvT2 hcheck ⊢
        rw [hnewTypes] at hienvT2 hcheck ⊢
        rw [hienvT2] at hcheck ⊢
        simp only [hcheck]
    case refine_5 =>
      intro n env tvs name t loc free names distinct ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
      have hinfT : ienv.infT = env.t := hrelSound.1
      let l : LocErrInfo := ⟨some loc, ienv.infT⟩
      let out : TypeEnv := ⟨nsEmpty, nsEmpty, nsSing name (tvs, typeNameSubst env.t t)⟩
      have hdups : checkDups l
          (fun n => MlString.concat [ofString "Duplicate type variable bindings for ",
            n, ofString " in type abbreviation ", name]) tvs st1 = (.success (), st1) :=
        (checkDups_success (state := InferState)
          l (fun n => MlString.concat [ofString "Duplicate type variable bindings for ",
            n, ofString " in type abbreviation ", name]) tvs st1 () st1).2
          ⟨rfl, distinct⟩
      have htn : typeNameCheckSubst l
          (fun tv => MlString.concat [ofString "Unbound type variable ", tv,
            ofString " in type abbreviation ", name]) ienv.infT tvs t st1 =
          (.success (typeNameSubst env.t t), st1) := by
        let err : MlString → MlString := fun tv => MlString.concat
          [ofString "Unbound type variable ", tv,
            ofString " in type abbreviation ", name]
        have hcomp := (typeNameCheckSubstCompThm (σ := InferState)
          (β := Unit) (γ := Unit) (δ := Unit)).1
          t l err ienv.infT tvs st1 ()
        have hfree : checkFreevarsAst tvs t = true := free
        have hnames : checkTypeNames ienv.infT t = true := by
          rw [hinfT]
          exact names
        simpa [err, hinfT] using hcomp ⟨hfree, hnames⟩
      have hcanon : TypeDCanon n env (.dtabbrev loc tvs name t) 0 out :=
        TypeDCanon.abbreviation n env tvs name t loc free names distinct
      have htenvOut : tenvOk out := typeDCanonTenvOk.1 n env _ 0 out hcanon htenvOk
      have hrelOut : envRelModel out
          ⟨nsEmpty, nsEmpty, nsSing name (tvs, typeNameSubst env.t t)⟩ := by
        have hti := envRelTenvToIenv out htenvOut
        have heq : tenvToIenv out =
            (⟨nsEmpty, nsEmpty, nsSing name (tvs, typeNameSubst env.t t)⟩ : Env) := by
          simp [tenvToIenv, nsMap, nsEmpty, out]
        rw [← heq]
        exact hti
      refine ⟨⟨nsEmpty, nsEmpty, nsSing name (tvs, typeNameSubst env.t t)⟩, st1,
        hrelOut, ?_, ?_⟩
      · simp [hnext]
      · simp only [inferDeclModel]
        dsimp only [l] at hdups htn ⊢
        simp only [hdups, htn, Flapjack.Translator.Monadic.MonadBase.ignoreBind,
          Flapjack.Translator.Monadic.MonadBase.bind,
          Flapjack.Translator.Monadic.MonadBase.ret]
    case refine_6 =>
      intro n env name ts loc free names ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
      have hinfT : ienv.infT = env.t := hrelSound.1
      let l : LocErrInfo := ⟨some loc, ienv.infT⟩
      let err : MlString → MlString := fun tv => MlString.concat
        [ofString "Type variable ", tv,
          ofString " found in declaration of exception ", name,
          ofString ". Type variables are not allowed in exception declarations."]
      let out : TypeEnv :=
        ⟨nsEmpty, nsSing name ([], ts.map (typeNameSubst env.t), TexnNum), nsEmpty⟩
      have htn : typeNameCheckSubstList l err ienv.infT [] ts st1 =
          (.success (ts.map (typeNameSubst env.t)), st1) := by
        have hcomp := (typeNameCheckSubstCompThm (σ := InferState)
          (β := Unit) (γ := Unit) (δ := Unit)).2
          ts l err ienv.infT [] st1 () ()
        have hfree : ∀ t ∈ ts, checkFreevarsAst [] t = true :=
          fun t ht => (List.all_eq_true.mp free) t ht
        have hnames : ∀ t ∈ ts, checkTypeNames ienv.infT t = true := by
          intro t ht
          rw [hinfT]
          exact (List.all_eq_true.mp names) t ht
        simpa [err, hinfT] using hcomp ⟨hfree, hnames⟩
      have hcanon : TypeDCanon n env (.dexn loc name ts) 0 out :=
        TypeDCanon.exception n env name ts loc free names
      have htenvOut : tenvOk out := typeDCanonTenvOk.1 n env _ 0 out hcanon htenvOk
      have hrelOut : envRelModel out
          ⟨nsEmpty, nsSing name ([], ts.map (typeNameSubst env.t), TexnNum), nsEmpty⟩ := by
        have hti := envRelTenvToIenv out htenvOut
        have heq : tenvToIenv out =
            (⟨nsEmpty, nsSing name ([], ts.map (typeNameSubst env.t), TexnNum),
              nsEmpty⟩ : Env) := by
          simp [tenvToIenv, nsMap, nsEmpty, out]
        rw [← heq]
        exact hti
      refine ⟨⟨nsEmpty, nsSing name ([], ts.map (typeNameSubst env.t), TexnNum), nsEmpty⟩,
        st1, hrelOut, ?_, ?_⟩
      · simp [hnext]
      · simp only [inferDeclModel]
        dsimp only [l, err, out] at htn ⊢
        simp only [htn, Flapjack.Translator.Monadic.MonadBase.bind,
          Flapjack.Translator.Monadic.MonadBase.ret]
    case refine_7 =>
      intro n env name ds count newEnv typed ih ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      obtain ⟨ienvM, stM, hrelM, hnextM, hrunM⟩ :=
        ih ienv st1 ⟨hrel, htids, hnext, hstart⟩
      have hrelOut : envRelModel (tenvLift name newEnv) (liftIenv name ienvM) := by
        simpa [envRelModel] using envRelLift newEnv ienvM name hrelM
      refine ⟨liftIenv name ienvM, stM, hrelOut, hnextM, ?_⟩
      simp only [inferDeclModel]
      simp only [hrunM, Flapjack.Translator.Monadic.MonadBase.bind,
        Flapjack.Translator.Monadic.MonadBase.ret]
    case refine_8 =>
      intro n env privateDs publicDs env1 env2 count1 count2 first second ih1 ih2 ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      obtain ⟨ienv1, stMid, hrel1, hnext1, hrun1⟩ :=
        ih1 ienv st1 ⟨hrel, htids, hnext, hstart⟩
      have hmidTids : infSetTidsIenv (fun id => id < stMid.nextId) ienv1 :=
        inferDeclInfSetTids.2 privateDs ienv st1 ienv1 stMid
          ⟨hrun1, by simpa [hnext] using hstart, by simpa [hnext] using htids⟩
      have hmidNext : stMid.nextId = n + count1 := by
        rw [hnext1, hnext]
      have hmidTids' : infSetTidsIenv (fun id => id < n + count1) ienv1 := by
        rwa [hmidNext] at hmidTids
      have hExtTids : infSetTidsIenv (fun id => id < n + count1)
          (extendDecIenv ienv1 ienv) :=
        infSetTidsExtendDecIenv (n + count1) ienv1 n ienv
          ⟨hmidTids', htids, by omega⟩
      have hExtRel : envRelModel (extendDecTenv env1 env)
          (extendDecIenv ienv1 ienv) := by
        simpa [envRelModel] using envRelExtend env1 ienv1 env ienv ⟨hrel1, hrel⟩
      obtain ⟨ienv2, st2, hrel2, hnext2, hrun2⟩ :=
        ih2 (extendDecIenv ienv1 ienv) stMid
          ⟨hExtRel, hExtTids, hmidNext, by omega⟩
      refine ⟨ienv2, st2, hrel2, ?_, ?_⟩
      · rw [hnext2, hmidNext]
        omega
      · simp only [inferDeclModel]
        simp only [hrun1, hrun2, Flapjack.Translator.Monadic.MonadBase.bind]
    case refine_9 =>
      intro n env ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      have hrelOut : envRelModel (⟨nsEmpty, nsEmpty, nsEmpty⟩ : TypeEnv) emptyEnv := by
        simpa [envRelModel] using envRelEmpty
      refine ⟨emptyEnv, st1, hrelOut, ?_, ?_⟩
      · simp [hnext]
      · simp only [inferDeclsModel, Flapjack.Translator.Monadic.MonadBase.ret]
    case refine_10 =>
      intro n env d ds env1 env2 count1 count2 head tail ih1 ih2 ienv st1 h
      rcases h with ⟨hrel, htids, hnext, hstart⟩
      obtain ⟨ienvD, stD, hrelD, hnextD, hrunD⟩ :=
        ih1 ienv st1 ⟨hrel, htids, hnext, hstart⟩
      have hmidTids : infSetTidsIenv (fun id => id < stD.nextId) ienvD :=
        inferDeclInfSetTids.1 d ienv st1 ienvD stD
          ⟨hrunD, by simpa [hnext] using hstart, by simpa [hnext] using htids⟩
      have hmidNext : stD.nextId = n + count1 := by
        rw [hnextD, hnext]
      have hmidTids' : infSetTidsIenv (fun id => id < n + count1) ienvD := by
        rwa [hmidNext] at hmidTids
      have hExtTids : infSetTidsIenv (fun id => id < n + count1)
          (extendDecIenv ienvD ienv) :=
        infSetTidsExtendDecIenv (n + count1) ienvD n ienv
          ⟨hmidTids', htids, by omega⟩
      have hExtRel : envRelModel (extendDecTenv env1 env)
          (extendDecIenv ienvD ienv) := by
        simpa [envRelModel] using envRelExtend env1 ienvD env ienv ⟨hrelD, hrel⟩
      obtain ⟨ienvRest, stRest, hrelRest, hnextRest, hrunRest⟩ :=
        ih2 (extendDecIenv ienvD ienv) stD
          ⟨hExtRel, hExtTids, hmidNext, by omega⟩
      have hrelOut : envRelModel (extendDecTenv env2 env1)
          (extendDecIenv ienvRest ienvD) := by
        simpa [envRelModel] using envRelExtend env2 ienvRest env1 ienvD
          ⟨hrelRest, hrelD⟩
      refine ⟨extendDecIenv ienvRest ienvD, stRest, hrelOut, ?_, ?_⟩
      · rw [hnextRest, hnextD]
        omega
      · simp only [inferDeclsModel]
        simp only [hrunD, hrunRest, Flapjack.Translator.Monadic.MonadBase.bind,
          Flapjack.Translator.Monadic.MonadBase.ret]

/-- Original `infer_d_complete_canon`: successful canonical declaration typing
yields a completing declaration-inference run whose inferred environment is
related to the canonical output environment. The inference and completion
models equal HOL's definitions on well-formed substitutions only; this theorem
has no `t_wfs` premise, as in HOL.
Length note: HOL is 765 lines from the Theorem line through QED (610-1374).
The four Lean modules Declaration.lean, DeclarationCommon.lean,
DeclarationLet.lean and DeclarationLetrec.lean total 2109 lines including
helpers and witnesses (about 2.8x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/inferCompleteScript.sml"
  "infer_d_complete_canon"
  (fmap_as_finite_support_relation := [InferState.subst])]
theorem inferDCompleteCanon :
    (∀ (d : Dec) (n : Nat) (tenv : TypeEnv) (ids : Nat) (tenv' : TypeEnv)
      (ienv : Env) (st1 : InferState),
      TypeDCanon n tenv d ids tenv' ∧
        envRelModel tenv ienv ∧
        infSetTidsIenv (fun id => id < n) ienv ∧
        st1.nextId = n ∧ Infer.startTypeId ≤ n →
      ∃ (ienv' : Env) (st2 : InferState),
        envRelModel tenv' ienv' ∧
        st2.nextId = st1.nextId + ids ∧
        inferDeclModel ienv d st1 = (.success ienv', st2)) ∧
    ∀ (ds : List Dec) (n : Nat) (tenv : TypeEnv) (ids : Nat) (tenv' : TypeEnv)
      (ienv : Env) (st1 : InferState),
      TypeDsCanon n tenv ds ids tenv' ∧
        envRelModel tenv ienv ∧
        infSetTidsIenv (fun id => id < n) ienv ∧
        st1.nextId = n ∧ Infer.startTypeId ≤ n →
      ∃ (ienv' : Env) (st2 : InferState),
        envRelModel tenv' ienv' ∧
        st2.nextId = st1.nextId + ids ∧
        inferDeclsModel ienv ds st1 = (.success ienv', st2) := by
  constructor
  · intro d n tenv ids tenv' ienv st1 h
    rcases h with ⟨hcanon, hrel, htids, hnext, hstart⟩
    exact inferDCompleteCanonAux.1 n tenv d ids tenv' hcanon ienv st1
      ⟨hrel, htids, hnext, hstart⟩
  · intro ds n tenv ids tenv' ienv st1 h
    rcases h with ⟨hcanon, hrel, htids, hnext, hstart⟩
    exact inferDCompleteCanonAux.2 n tenv ds ids tenv' hcanon ienv st1
      ⟨hrel, htids, hnext, hstart⟩

/-- Original `infer_ds_complete`: successful declaration-list typing yields a
completing declaration-list inference run, a remapping bijection and a related
canonical output environment. The inference and completion models equal HOL's
definitions on well-formed substitutions only; this theorem has no `t_wfs`
premise, as in HOL.
Length note: HOL is 69 lines from the Theorem line through QED (1376-1444).
Lean is 55 lines (about 0.8x). -/
@[hol "cakeml/compiler/inference/proofs/inferCompleteScript.sml"
  "infer_ds_complete"
  (fmap_as_finite_support_relation := [InferState.subst])]
theorem inferDsComplete
    (tenv : TypeEnv) (ds : List Dec) (ids : Set Nat) (tenv' : TypeEnv)
    (ienv : Env) (st1 : InferState)
    (h : TypeDs true tenv ds ids tenv' ∧
      envRelModel tenv ienv ∧
      infSetTidsIenv (fun id => id < st1.nextId) ienv ∧
      setTidsTenv (fun id => id < st1.nextId) tenv ∧
      Disjoint ids (fun id => id < st1.nextId) ∧
      Infer.startTypeId ≤ st1.nextId) :
    ∃ (g : Nat → Nat) (mapped_tenv' : TypeEnv) (ienv' : Env) (st2 : InferState),
      inferDeclsModel ienv ds st1 = (.success ienv', st2) ∧
      tenvEquiv (remapTenv g tenv') mapped_tenv' ∧
      envRelModel mapped_tenv' ienv' ∧
      st2.nextId = st1.nextId + ids.ncard := by
  rcases h with ⟨hds, hrel, htids, hset, hdisj, hstart⟩
  let tids : Set Nat := { id : Nat | id < st1.nextId }
  have hcanonResult := (show (∀ (extra : Bool) (env : TypeEnv) (d : Dec)
      (ids : Set Nat) (out : TypeEnv),
        TypeD extra env d ids out →
        ∀ (tids : Set Nat) (f : Nat → Nat) (n : Nat) (mapped : TypeEnv),
          extra = true ∧ Disjoint ids tids ∧ setTidsTenv tids env ∧
          Set.BijOn f tids (fun id => id < n) ∧ primTids true tids ∧
          goodRemap f ∧ tenvEquiv (remapTenv f env) mapped →
          ∃ (g : Nat → Nat) (mappedOut : TypeEnv),
            setTidsTenv (tids ∪ ids : Set Nat) out ∧ primTids false ids ∧
            ids.Finite ∧ Set.BijOn g ids (fun id => id < ids.ncard) ∧
            TypeDCanon n mapped d ids.ncard mappedOut ∧
            tenvEquiv (remapTenv (extendBij f g ids n) out) mappedOut) ∧
        (∀ (extra : Bool) (env : TypeEnv) (ds : List Dec) (ids : Set Nat)
          (out : TypeEnv),
          TypeDs extra env ds ids out →
          ∀ (tids : Set Nat) (f : Nat → Nat) (n : Nat) (mapped : TypeEnv),
            extra = true ∧ Disjoint ids tids ∧ setTidsTenv tids env ∧
            Set.BijOn f tids (fun id => id < n) ∧ primTids true tids ∧
            goodRemap f ∧ tenvEquiv (remapTenv f env) mapped →
            ∃ (g : Nat → Nat) (mappedOut : TypeEnv),
              setTidsTenv (tids ∪ ids : Set Nat) out ∧ primTids false ids ∧
              ids.Finite ∧ Set.BijOn g ids (fun id => id < ids.ncard) ∧
              TypeDsCanon n mapped ds ids.ncard mappedOut ∧
              tenvEquiv (remapTenv (extendBij f g ids n) out) mappedOut) from
    typeDTypeDCanon).2 true tenv ds ids tenv' hds tids id st1.nextId tenv ?_
  · rcases hcanonResult with
      ⟨g0, mappedOut, _hsetOut, _hprimOut, _hfinOut, _hbijG, hcanon, htevOut⟩
    obtain ⟨ienv', st2, hrelOut, hnextOut, hrunOut⟩ :=
      inferDCompleteCanon.2 ds st1.nextId tenv ids.ncard mappedOut ienv st1
        ⟨hcanon, hrel, htids, rfl, hstart⟩
    exact ⟨extendBij id g0 ids st1.nextId, mappedOut, ienv', st2,
      hrunOut, htevOut, hrelOut, hnextOut⟩
  · refine ⟨rfl, hdisj, hset, ?_, ?_, ?_, ?_⟩
    · simpa only [tids] using Set.bijOn_id { id : Nat | id < st1.nextId }
    · simpa only [tids, Set.mem_ofPred_eq] using
        startTypeIdPrimTidsCount st1.nextId hstart
    · unfold goodRemap
      simp
    · simpa only [remapTenvId, id_eq] using tenvEquivRefl tenv

end Flapjack.Compiler.Inference.InferComplete
