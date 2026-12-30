module

public import Flapjack.Compiler.Inference.InferEComplete.PesComplete
public import Flapjack.Compiler.Inference.InferEComplete.ConstrainOpComplete
public import Flapjack.Compiler.Inference.InferEComplete.DbSubst
public import Flapjack.Compiler.Inference.InferEComplete.SubstCheck
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.Compiler.Inference.EnvRel.Walkstar
public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
public import Flapjack.Compiler.Inference.Infer.TypeNameCheck
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.Expression
public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.TypeSoundInvariants

@[expose] public section

/-! Expression-inference completeness: `infer_e_complete` from
`infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.AstHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL Flapjack.NamespaceHOL
  Flapjack.TypeSoundInvariants
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

namespace InferECompleteWitness

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential witness for the result map `s0` (HOL `s'`). -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferEComplete_s0
    (s0 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup = s0.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

end InferECompleteWitness

private theorem forall_mem_zip_local {α β : Type} {r : α × β → Prop}
    {xs : List α} {ys : List β}
    (h : ∀ (i : Nat) (hi : i < xs.length) (hj : i < ys.length),
      r (xs.get ⟨i, hi⟩, ys.get ⟨i, hj⟩)) :
    ∀ p ∈ xs.zip ys, r p := by
  intro p hp
  obtain ⟨i, hiZip, hpEq⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zip] at hpEq
  have hiA : i < xs.length := List.lt_length_left_of_zip hiZip
  have hiB : i < ys.length := List.lt_length_right_of_zip hiZip
  rw [← hpEq]
  exact h i hiA hiB

private theorem zipWith_fst_congr_map_zip {α β γ δ ε : Type}
    {xs : List (α × β)} {ys : List (α × γ)} {zs : List δ}
    (g : α → δ → ε)
    (h : xs.map Prod.fst = ys.map Prod.fst) :
    List.zipWith (fun x z => g x.1 z) xs zs =
      (ys.zip zs).map (fun p => g p.1.1 p.2) := by
  have hl : xs.length = ys.length := by
    simpa using congrArg List.length h
  apply List.ext_getElem
  · simp [List.length_zipWith, List.length_zip, List.length_map, hl]
  · intro i hiL hiR
    have hiX : i < xs.length := by
      have hm : i < min xs.length zs.length := by
        simpa [List.length_zipWith] using hiL
      exact lt_of_lt_of_le hm (min_le_left _ _)
    have hiZ : i < zs.length := by
      have hm : i < min xs.length zs.length := by
        simpa [List.length_zipWith] using hiL
      exact lt_of_lt_of_le hm (min_le_right _ _)
    have hiY : i < ys.length := by
      rw [← hl]
      exact hiX
    have hLget : (List.zipWith (fun x z => g x.1 z) xs zs)[i]'hiL =
        g (xs[i]'hiX).1 (zs[i]'hiZ) := List.getElem_zipWith
    have hRget : ((ys.zip zs).map (fun p => g p.1.1 p.2))[i]'hiR =
        g (ys[i]'hiY).1 (zs[i]'hiZ) := by
      rw [List.getElem_map, List.getElem_zip]
    rw [hLget, hRget]
    have hxi : (xs[i]'hiX).1 = (ys[i]'hiY).1 := by
      have hmap := congrArg (fun l : List α => l[i]?) h
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hiX, List.getElem?_eq_getElem hiY] at hmap
      simpa only [Option.map_some, Option.some.injEq] using hmap
    rw [hxi]

private theorem tschemeApproxZeroOfWalk (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) (t : SemanticT) (u : InferT)
    (hw : tWfs s) (hfree : checkFreevars tvs [] t = true)
    (hwalk : tWalkstar s u = unconvertT t) :
    tschemeApproxModel tvs s (0, unconvertT t) (0, u) := by
  have hcheck : checkT tvs (fun _ => False) (unconvertT t) :=
    checkFreevarsToCheckT tvs t () hfree
  have hfix : tWalkstar s (unconvertT t) = unconvertT t :=
    tWalkstarNoVars tvs (unconvertT t) s ⟨hw, hcheck⟩
  refine ⟨[], rfl, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro inst hi
    have hnil : inst = [] := List.length_eq_zero_iff.mp hi
    subst hnil
    simp [inferDeBruijnSubstId.1, hfix, hwalk]

private theorem convertT_walkstar_app_local
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (ts : List InferT) (tc : Nat) :
    convertT (tWalkstar s (.app ts tc)) =
      .app (ts.map (fun x => convertT (tWalkstar s x))) tc := by
  rw [(tWalkstarEqn1 s 0 ts tc hw).2]
  rw [convertTEqn.2]
  simp only [List.map_map, Function.comp_def]

private theorem convertT_walkstar_appNil_local
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) (n : Nat) :
    convertT (tWalkstar s (.app [] n)) = .app [] n := by
  rw [convertT_walkstar_app_local s hw [] n]
  simp

private theorem nsBind_eq_nsAppend_alistToNs {M N V : Type} (x : N) (v : V)
    (env : Namespace M N V) :
    nsBind x v env = nsAppend (alistToNs [(x, v)]) env := by
  cases env with
  | bind vals mods => rfl

private theorem simpTenvInvCOne {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (name : α) (t : SemanticT) (t' : InferT)
    (hfree : checkFreevars tvs [] t = true)
    (hwalk : unconvertT t = tWalkstar s t') :
    simpTenvInvC s tvs [(name, t')] [(name, t)] := by
  unfold simpTenvInvC
  constructor
  · intro n t0 hlook
    by_cases hsame : n = name
    · rw [hsame]
      simp [holALookup] at hlook
      rcases hlook with ⟨_, ht⟩
      subst t0
      refine ⟨hfree, t', ?_, hwalk⟩
      simp [holALookup]
    · simp [holALookup, hsame] at hlook
  · intro n t0 hlook
    by_cases hsame : n = name
    · rw [hsame]
      refine ⟨t, ?_⟩
      simp [holALookup]
    · simp [holALookup, hsame] at hlook

private theorem envRelCompleteBindOne
    (newMap oldMap : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (ienv : Env) (tenv : TypeEnv) (tenvE : TenvValExp)
    (name : MlString) (sem : SemanticT) (inf : InferT)
    (hbase : envRelCompleteModel oldMap ienv tenv tenvE)
    (hcompat : tCompat oldMap newMap) (hdom : oldMap.domain ⊆ newMap.domain)
    (hfree : checkFreevars tvs [] sem = true)
    (hwalk : unconvertT sem = tWalkstar newMap inf) :
    envRelCompleteModel newMap
      { ienv with infV := nsBind name (0, inf) ienv.infV }
      tenv (.bindName name 0 sem tenvE) := by
  have hsimp := simpTenvInvCOne newMap tvs name sem inf hfree hwalk
  have hres := envRelCompleteBindList newMap oldMap tvs ienv tenv tenvE
    [(name, sem)] [(name, inf)] hbase hcompat hdom hsimp
  simpa [bindVarList, nsBind_eq_nsAppend_alistToNs] using hres

/-- Original `infer_e_complete`: type inference is complete for declarative
typing of expressions, expression lists and mutually recursive function
groups, preserving the constraint completion relation and compatibility.
The relation qualifier names the `InferState.subst` field and the standalone
map `s`, with the same-module witness
`holFmapAsFiniteSupportRelationWitness_InferState`. The existential qualifier
names `s0` in each of the three conjunct conclusions, with the same-module
witness `holFmapAsFiniteSupportExistentialWitness_inferEComplete_s0`. The
substitution, unification and walkstar models are equal to HOL's definitions
for well-formed substitutions only, outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. Length note: HOL is
1,060 lines from the Theorem line through QED (1767-2826), Lean is 2,580
lines including private helpers and witnesses (about 2.4x), disclosed over
2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "infer_e_complete"
  (fmap_as_finite_support_relation := [InferState.subst, s])
  (fmap_as_finite_support_existentials := [s0])]
theorem inferEComplete :
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (e : AstHOL.Exp)
      (t : SemanticT),
      TypeE tenv tenvE e t →
      ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        tWfs st.subst ∧
        st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
        subCompletion (numTvs tenvE) st.nextUvar st.subst constraints s ∧
        s.domain = {k : Nat | k < st.nextUvar} ∧
        envRelCompleteModel s ienv tenv tenvE →
        ∃ (t' : InferT) (st' : InferState),
        ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferExpModel loc ienv e st = (.success t', st') ∧
          subCompletion (numTvs tenvE) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          t = convertT (tWalkstar s0 t')) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (es : List AstHOL.Exp)
      (ts : List SemanticT),
      TypeEs tenv tenvE es ts →
      ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        tWfs st.subst ∧
        st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
        subCompletion (numTvs tenvE) st.nextUvar st.subst constraints s ∧
        s.domain = {k : Nat | k < st.nextUvar} ∧
        envRelCompleteModel s ienv tenv tenvE →
        ∃ (ts' : List InferT) (st' : InferState),
        ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferExpListModel loc ienv es st = (.success ts', st') ∧
          subCompletion (numTvs tenvE) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          ts = ts'.map (fun x => convertT (tWalkstar s0 x))) ∧
    ∀ (tenv : TypeEnv) (tenvE : TenvValExp)
      (funs : List (MlString × MlString × AstHOL.Exp))
      (bindings : List (MlString × SemanticT)),
      TypeFuns tenv tenvE funs bindings →
      ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        tWfs st.subst ∧
        st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
        subCompletion (numTvs tenvE) st.nextUvar st.subst constraints s ∧
        s.domain = {k : Nat | k < st.nextUvar} ∧
        envRelCompleteModel s ienv tenv tenvE →
        ∃ (env' : List InferT) (st' : InferState),
        ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferFunsModel loc ienv funs st = (.success env', st') ∧
          subCompletion (numTvs tenvE) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          bindings.map Prod.snd =
            env'.map (fun x => convertT (tWalkstar s0 x)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro tenv tenvE e t htyped
    let P := fun (localEnv : TenvValExp) (e0 : AstHOL.Exp) (t0 : SemanticT)
        (_ : TypeE tenv localEnv e0 t0) =>
      ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        tWfs st.subst ∧
        st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
        subCompletion (numTvs localEnv) st.nextUvar st.subst constraints s ∧
        s.domain = {k : Nat | k < st.nextUvar} ∧
        envRelCompleteModel s ienv tenv localEnv →
        ∃ (t' : InferT) (st' : InferState),
        ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferExpModel loc ienv e0 st = (.success t', st') ∧
          subCompletion (numTvs localEnv) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          t0 = convertT (tWalkstar s0 t')
    let Ps := fun (localEnv : TenvValExp) (es0 : List AstHOL.Exp)
        (ts0 : List SemanticT) (_ : TypeEs tenv localEnv es0 ts0) =>
      ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        tWfs st.subst ∧
        st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
        subCompletion (numTvs localEnv) st.nextUvar st.subst constraints s ∧
        s.domain = {k : Nat | k < st.nextUvar} ∧
        envRelCompleteModel s ienv tenv localEnv →
        ∃ (ts' : List InferT) (st' : InferState),
        ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferExpListModel loc ienv es0 st = (.success ts', st') ∧
          subCompletion (numTvs localEnv) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          ts0 = ts'.map (fun x => convertT (tWalkstar s0 x))
    let Pf := fun (localEnv : TenvValExp)
        (funs0 : List (MlString × MlString × AstHOL.Exp))
        (bindings0 : List (MlString × SemanticT))
        (_ : TypeFuns tenv localEnv funs0 bindings0) =>
      ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        tWfs st.subst ∧
        st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
        subCompletion (numTvs localEnv) st.nextUvar st.subst constraints s ∧
        s.domain = {k : Nat | k < st.nextUvar} ∧
        envRelCompleteModel s ienv tenv localEnv →
        ∃ (env' : List InferT) (st' : InferState),
        ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferFunsModel loc ienv funs0 st = (.success env', st') ∧
          subCompletion (numTvs localEnv) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          bindings0.map Prod.snd =
            env'.map (fun x => convertT (tWalkstar s0 x))
    let Pb := fun (localEnv : TenvValExp) (input output : SemanticT)
        (clauses : List (Pat × AstHOL.Exp))
        (_ : TypeBranches tenv localEnv input output clauses) =>
      ∀ x ∈ clauses, ∃ bindings : List (MlString × SemanticT),
        (patBindings x.1).Nodup ∧
        TypeP (numTvs localEnv) tenv x.1 input bindings ∧
        TypeE tenv (bindVarList 0 bindings localEnv) x.2 output ∧
        ∀ (loc : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
          (st : InferState) (constraints : List (InferT × InferT)),
          ienvOk (fun k => k < st.nextUvar) ienv ∧
          tWfs st.subst ∧
          st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
          subCompletion (numTvs (bindVarList 0 bindings localEnv))
            st.nextUvar st.subst constraints s ∧
          s.domain = {k : Nat | k < st.nextUvar} ∧
          envRelCompleteModel s ienv tenv (bindVarList 0 bindings localEnv) →
          ∃ (t' : InferT) (st' : InferState),
          ∃ (s0 : HolFiniteMapExact Nat InferT)
            (constraints' : List (InferT × InferT)),
            inferExpModel loc ienv x.2 st = (.success t', st') ∧
            subCompletion (numTvs localEnv) st'.nextUvar st'.subst constraints' s0 ∧
            st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
            s0.domain = {k : Nat | k < st'.nextUvar} ∧
            tCompat s s0 ∧
            output = convertT (tWalkstar s0 t')
    first
    | refine TypeE.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf)
        (motive_4 := Pb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ htyped
    | refine TypeEs.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf)
        (motive_4 := Pb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ htyped
    | refine TypeFuns.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf)
        (motive_4 := Pb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ htyped
    all_goals dsimp only [P, Ps, Pf, Pb] at *
    case refine_1 =>
      intro localEnv n loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨.app [] 5, st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, ?_⟩
      · simp [inferExpModel, ret]
      · exact (convertT_walkstar_appNil_local s hwS 5).symm
    case refine_2 =>
      intro localEnv c loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨.app [] 2, st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, ?_⟩
      · simp [inferExpModel, ret]
      · exact (convertT_walkstar_appNil_local s hwS 2).symm
    case refine_3 =>
      intro localEnv str loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨.app [] 8, st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, ?_⟩
      · simp [inferExpModel, ret]
      · exact (convertT_walkstar_appNil_local s hwS 8).symm
    case refine_4 =>
      intro localEnv w loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨.app [] 12, st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, ?_⟩
      · simp [inferExpModel, ret]
      · exact (convertT_walkstar_appNil_local s hwS 12).symm
    case refine_5 =>
      intro localEnv w loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨.app [] 11, st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, ?_⟩
      · simp [inferExpModel, ret]
      · exact (convertT_walkstar_appNil_local s hwS 11).symm
    case refine_6 =>
      intro localEnv w loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨.app [] 14, st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, ?_⟩
      · simp [inferExpModel, ret]
      · exact (convertT_walkstar_appNil_local s hwS 14).symm
    case refine_10 =>
      intro localEnv es types h ih loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨ts', st', s0, cs', hrunList, hsub', hdomSt', hdomS0,
        hcompat, hEqTypes⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt' : tWfs st'.subst :=
        inferExpWfs.2.1 loc ienv es st st' ts' ⟨hrunList, hwSt⟩
      have hwS0 : tWfs s0 :=
        subCompletionWfs (numTvs localEnv) st'.nextUvar st'.subst cs' s0
          ⟨hwSt', hsub'⟩
      refine ⟨.app ts' 9, st', s0, cs', ?_, hsub', hdomSt', hdomS0,
        hcompat, ?_⟩
      · simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨ts', st', hrunList, ?_⟩
        exact (retSuccess (InferT.app ts' 9) st' (InferT.app ts' 9) st').mpr
          ⟨rfl, rfl⟩
      · rw [convertT_walkstar_app_local s0 hwS0 ts' 9, hEqTypes]
    case refine_19 =>
      intro localEnv e typ free names h ih loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      let tAnn : SemanticT := typeNameSubst tenv.t typ
      let err : MlString → MlString := fun tv =>
        MlString.concat [ofString "Type variable ", tv,
          ofString " found in type annotation. ",
          ofString "Type variables are not supported in type annotations."]
      obtain ⟨t', st', s0, cs', hrunE, hsub', hdomSt', hdomS0,
        hcompat, hEqE⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt' : tWfs st'.subst :=
        inferExpWfs.1 loc ienv e st st' t' ⟨hrunE, hwSt⟩
      have hwS0 : tWfs s0 := hcompat.2.1
      have habbrev : tenvAbbrevOk tenv.t := by
        rw [← hrel.1]
        exact hienv.2.2
      have hnamesInf : checkTypeNames ienv.infT typ = true := by
        rw [hrel.1]
        exact names
      have hnameRun : typeNameCheckSubst loc err ienv.infT [] typ st' =
          ((.success tAnn : Exc SemanticT (Option Locs × MlString)), st') := by
        rw [typeNameCheckSubstSuccess.1 typ loc err ienv.infT [] tAnn st' st']
        refine ⟨rfl, ?_, free, hnamesInf⟩
        dsimp only [tAnn]
        rw [hrel.1]
      have hcheckT0 := checkT_tWalkstar_exp_local loc ienv e st st' t'
        (numTvs localEnv) cs' s0 hrunE hienv.1 hwSt hsub' hdomS0
      have hunconvAnn : unconvertT tAnn = tWalkstar s0 t' := by
        have h := congrArg unconvertT hEqE
        rw [checkTEmptyUnconvertConvertId (tWalkstar s0 t')
          (numTvs localEnv) hcheckT0] at h
        exact h
      have hfreeAnn : checkFreevars (numTvs localEnv) [] tAnn = true := by
        dsimp only [tAnn]
        exact Flapjack.TypeSysProps.checkFreevarsTypeNameSubst [] typ
          (numTvs localEnv) tenv.t ⟨habbrev, names, free⟩
      have hsubstAnn : inferTypeSubst [] tAnn = unconvertT tAnn :=
        (inferTypeSubstNil (numTvs localEnv)).1 tAnn hfreeAnn
      have hwalkAnn : tWalkstar s0 t' =
          tWalkstar s0 (inferTypeSubst [] tAnn) := by
        rw [hsubstAnn, hunconvAnn]
        exact (tWalkstarIdempotent s0 hwS0 t').symm
      obtain ⟨stA, si, hadd, hnuA, _hniA, hsubA, hdomSi, hdomStA,
        _hcompSiS0, hcompS0Si, hwStA, _hgroundSi⟩ :=
        addConstraintCompletion loc (numTvs localEnv) st' s0 cs'
          t' (inferTypeSubst [] tAnn) hwSt' hsub' hdomS0 hwalkAnn
      have hdomSiA : si.domain = {k : Nat | k < stA.nextUvar} := by
        rw [hdomSi, hdomS0, hnuA]
      have hwSi : tWfs si := hcompS0Si.2.1
      have hwalkFinal := walkstar_eq_of_compat_closed (numTvs localEnv)
        s0 si t' hcompS0Si hwSi hcheckT0
      have hpop : ∃ (t' : InferT) (st' : InferState),
          ∃ (s0 : HolFiniteMapExact Nat InferT)
            (constraints' : List (InferT × InferT)),
          inferExpModel loc ienv (.tannot e typ) st = (.success t', st') ∧
          subCompletion (numTvs localEnv) st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧ tAnn = convertT (tWalkstar s0 t') := by
        refine ⟨t', stA, si, cs', ?_, hsubA, hdomStA, hdomSiA, ?_, ?_⟩
        · simp only [inferExpModel]
          rw [bindSuccess]
          refine ⟨t', st', hrunE, ?_⟩
          rw [bindSuccess]
          refine ⟨tAnn, st', hnameRun, ?_⟩
          rw [ignoreBindSuccess]
          refine ⟨(), stA, hadd, ?_⟩
          exact (retSuccess t' stA t' stA).mpr ⟨rfl, rfl⟩
        · exact tCompatTrans s s0 si ⟨hcompat, hcompS0Si⟩
        · exact hEqE.trans (congrArg convertT hwalkFinal).symm
      exact hpop
    case refine_20 =>
      intro localEnv e newLoc t h ih loc s ienv st constraints hpre
      have hres := ih { loc with loc := some newLoc } s ienv st constraints hpre
      simpa [inferExpModel] using hres
    case refine_21 =>
      intro localEnv loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨[], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, rfl⟩
      simp [inferExpListModel, ret]
    case refine_22 =>
      intro localEnv e es t ts hh ht ihh iht loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨t1, st1, s1, cs1, hrunE, hsub1, hdomSt1, hdomS1,
        hcompat1, hEq1⟩ := ihh loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hle1 := inferExpNextUvarMono.1 loc ienv e st st1 t1 hrunE
      have hienv1 := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
      have hwSt1 := inferExpWfs.1 loc ienv e st st1 t1 ⟨hrunE, hwSt⟩
      have hdomIncl1 : s.domain ⊆ s1.domain := by
        intro k hk
        rw [hdomS] at hk
        rw [hdomS1]
        simp only [Set.mem_ofPred_eq] at hk ⊢
        omega
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hrel1 := envRelCompleteTCompat s s1 ienv tenv localEnv
        ⟨hcompat1, hdomIncl1, hwS1, hrel⟩
      obtain ⟨tsTail, st2, s2, cs2, hrunTail, hsub2, hdomSt2, hdomS2,
        hcompat2, hEqTail⟩ := iht loc s1 ienv st1 cs1
          ⟨hienv1, hwSt1, hdomSt1, hsub1, hdomS1, hrel1⟩
      have hwS2 : tWfs s2 := hcompat2.2.1
      have hcheck1 := checkT_tWalkstar_exp_local loc ienv e st st1 t1
        (numTvs localEnv) cs1 s1 hrunE hienv.1 hwSt hsub1 hdomS1
      have hwalkHead := walkstar_eq_of_compat_closed (numTvs localEnv) s1 s2 t1
        hcompat2 hwS2 hcheck1
      have hconvHead : convertT (tWalkstar s2 t1) =
          convertT (tWalkstar s1 t1) := congrArg convertT hwalkHead
      refine ⟨t1 :: tsTail, st2, s2, cs2, ?_, hsub2, hdomSt2, hdomS2,
        tCompatTrans s s1 s2 ⟨hcompat1, hcompat2⟩, ?_⟩
      · simp only [inferExpListModel]
        rw [bindSuccess]
        refine ⟨t1, st1, hrunE, ?_⟩
        rw [bindSuccess]
        refine ⟨tsTail, st2, hrunTail, ?_⟩
        exact (retSuccess (t1 :: tsTail) st2 (t1 :: tsTail) st2).mpr
          ⟨rfl, rfl⟩
      · simp only [List.map_cons, List.cons.injEq]
        constructor
        · exact hEq1.trans hconvHead.symm
        · exact hEqTail
    case refine_23 =>
      intro localEnv loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS := subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
        constraints s ⟨hwSt, hsub⟩
      refine ⟨[], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwS, rfl⟩
      simp [inferFunsModel, ret]
    case refine_7 =>
      intro localEnv e t free h ih loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨tE, stE, sE, csE, hrunE, hsubE, hdomStE, hdomSE,
        hcompatE, hEqE⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwStE : tWfs stE.subst :=
        inferExpWfs.1 loc ienv e st stE tE ⟨hrunE, hwSt⟩
      have hwSE : tWfs sE := hcompatE.2.1
      have hgroundE : ∀ uv : Nat, uv ∈ sE.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sE (.uvar uv)) := by
        intro uv huv
        exact hsubE.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hcheckTE0 : checkT 0 (fun k => k < stE.nextUvar) tE :=
        inferExpCheckT.1 loc ienv e st stE tE ⟨hrunE, hienv.1⟩
      have hless := (checkTLess sE (numTvs localEnv)
        (fun k => k < stE.nextUvar)).1 tE ⟨hwSE, hgroundE, hcheckTE0⟩
      have hpred : (fun v : Nat => v < stE.nextUvar ∧ v ∉ sE.domain) =
          fun _ => False := by
        funext v
        have hv : v ∈ sE.domain ↔ v < stE.nextUvar := by
          rw [hdomSE]
          simp
        simp [hv]
      rw [hpred] at hless
      have hconvApp : tWalkstar sE tE = .app [] 3 := by
        have h := congrArg unconvertT hEqE
        rw [checkTEmptyUnconvertConvertId (tWalkstar sE tE)
          (numTvs localEnv) hless] at h
        simpa [unconvertT, unconvertTList] using h.symm
      have hwalkApp : tWalkstar sE (.app [] 3) = .app [] 3 := by
        have h := (tWalkstarEqn1 sE 0 [] 3 hwSE).2
        simp at h
        exact h
      have hwalkEq : tWalkstar sE tE = tWalkstar sE (.app [] 3) :=
        hconvApp.trans hwalkApp.symm
      obtain ⟨stA, si, hadd, hnuA, _hniA, hsubA, hdomSi, hdomStA,
        hcompSiE, hcompESi, hwStA, hgroundSi⟩ :=
        addConstraintCompletion loc (numTvs localEnv) stE sE csE tE (.app [] 3)
          hwStE hsubE hdomSE hwalkEq
      have hwSi : tWfs si := hcompSiE.1
      have hdomSiA : si.domain = {k : Nat | k < stA.nextUvar} := by
        rw [hdomSi, hdomSE, hnuA]
      have hgroundSiMem : ∀ uv : Nat, uv ∈ si.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar si (.uvar uv)) := hgroundSi
      have hExt := extendOneProps stA si csE (numTvs localEnv) t
        ⟨hwStA, hwSi, hsubA.1, hgroundSiMem, free, hdomSiA⟩
      dsimp only at hExt
      rcases hExt with ⟨hwFin, _hpureSiFin, hsubSiFin, _hsubStFin,
        hcombinedFin, hdomFin, hwalkFin, hgroundFin⟩
      let stFinal : InferState := { stA with nextUvar := stA.nextUvar + 1 }
      let finS : HolFiniteMapExact Nat InferT :=
        si.updateListEq [(stA.nextUvar, unconvertT t)]
      let csFinal : List (InferT × InferT) :=
        csE ++ [(.uvar stA.nextUvar, unconvertT t)]
      have hrunFresh : freshUvar (ε := Option Locs × MlString) stA =
          (.success (InferT.uvar stA.nextUvar), stFinal) :=
        (freshUvarSuccess stA (InferT.uvar stA.nextUvar) stFinal).mpr ⟨rfl, rfl⟩
      have hrunRaise : inferExpModel loc ienv (.raise e) st =
          (.success (InferT.uvar stA.nextUvar), stFinal) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨tE, stE, hrunE, ?_⟩
        rw [bindSuccess]
        refine ⟨(), stA, hadd, ?_⟩
        rw [bindSuccess]
        refine ⟨InferT.uvar stA.nextUvar, stFinal, hrunFresh, ?_⟩
        exact (retSuccess (InferT.uvar stA.nextUvar) stFinal
          (InferT.uvar stA.nextUvar) stFinal).mpr ⟨rfl, rfl⟩
      have hdomFin' : finS.domain = {k : Nat | k < stA.nextUvar + 1} := hdomFin
      have hgroundFin' : ∀ uv : Nat, uv ∈ finS.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar finS (.uvar uv)) := hgroundFin
      have hsubFinal : subCompletion (numTvs localEnv) stFinal.nextUvar
          stFinal.subst csFinal finS := by
        refine ⟨?_, ?_, ?_⟩
        · simpa only [csFinal, stFinal, finS] using hcombinedFin
        · intro k hk
          have hlt : k < stA.nextUvar + 1 := by simpa [stFinal] using hk
          have hmem : k ∈ finS.domain := by
            rw [hdomFin']
            exact hlt
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hgroundFin' uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hdomStFinal : stFinal.subst.domain ⊆ {k : Nat | k < stFinal.nextUvar} := by
        intro k hk
        have hk' : k < stA.nextUvar := by simpa using hdomStA hk
        change k < stA.nextUvar + 1
        omega
      have hdomFinFinal : finS.domain = {k : Nat | k < stFinal.nextUvar} := by
        change finS.domain = {k : Nat | k < stA.nextUvar + 1}
        exact hdomFin'
      have hcompSiFin : tCompat si finS :=
        submapTCompat finS si ⟨hwFin, hsubSiFin⟩
      have hcompatESi : tCompat sE si := hcompESi
      have hcompatFinal : tCompat s finS :=
        tCompatTrans s si finS
          ⟨tCompatTrans s sE si ⟨hcompatE, hcompatESi⟩, hcompSiFin⟩
      refine ⟨InferT.uvar stA.nextUvar, stFinal, finS, csFinal, hrunRaise,
        hsubFinal, hdomStFinal, hdomFinFinal, hcompatFinal, ?_⟩
      have hwalkFin' : tWalkstar finS (.uvar stA.nextUvar) = unconvertT t :=
        hwalkFin
      rw [hwalkFin']
      exact (checkFreevarsEmptyConvertUnconvertId t (numTvs localEnv) free).symm
    case refine_11 =>
      intro localEnv name t args tvs arity free hlookup loc s ienv st
        constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      rcases hrel with ⟨_hinfT, _hinfC, hrelV⟩
      obtain ⟨⟨nfree, hfreeT⟩, tvs2, t2, hns, happrox⟩ :=
        hrelV name tvs t hlookup
      have hwS : tWfs s :=
        subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
          constraints s ⟨hwSt, hsub⟩
      let unargs : List InferT := args.map unconvertT
      have hLenUnargs : unargs.length = tvs := by
        simp [unargs, arity]
      have hUnargsCheck : ∀ x ∈ unargs,
          checkT (numTvs localEnv) (fun _ => False) x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        have hfreeA : checkFreevars (numTvs localEnv) [] a = true :=
          (List.all_eq_true.mp free) a ha
        exact checkFreevarsToCheckT (numTvs localEnv) a () hfreeA
      obtain ⟨subst', hlenSubst, hcheckSubst, hwalkSubst⟩ :=
        tschemeApproxModelThm t2 (numTvs localEnv) s tvs tvs2
          (unconvertT t) hwS happrox unargs ⟨hLenUnargs, hUnargsCheck⟩
      have hgroundS : ∀ uv : Nat, uv ∈ s.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s (.uvar uv)) := by
        intro uv huv
        exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      let tsExt : List SemanticT :=
        subst'.map (fun x => convertT (tWalkstar s x))
      have hcheckTsExt : ∀ x ∈ tsExt,
          checkFreevars (numTvs localEnv) [] x = true := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        apply checkTToCheckFreevars (numTvs localEnv) (fun _ => False)
        apply checkTWalkstar.1 y (numTvs localEnv) s
        exact ⟨hwS, hcheckSubst y hy, hgroundS⟩
      have hExt := extendMultiProps st constraints s tsExt (numTvs localEnv)
        ⟨hwSt, hwS, hsub.1, hgroundS, hcheckTsExt, hdomS⟩
      dsimp only at hExt
      rcases hExt with ⟨_hnewPure, hcombined, hwSExt, hsubmapSExt,
        _hsubmapStExt, hdomSExt, hExtWalk, hgroundExt⟩
      let st1 : InferState := { st with nextUvar := st.nextUvar + tvs2 }
      let uvars : List InferT :=
        (List.range tvs2).map (fun i => InferT.uvar (st.nextUvar + i))
      let sExt : HolFiniteMapExact Nat InferT :=
        s.updateListEq (((List.range tsExt.length).map
          (fun i => st.nextUvar + i)).zip (tsExt.map unconvertT))
      let csExt : List (InferT × InferT) := constraints ++
        (((List.range tsExt.length).map (fun i => st.nextUvar + i)).map
          InferT.uvar).zip (tsExt.map unconvertT)
      have hlenTsExt : tsExt.length = tvs2 := by
        simp [tsExt, hlenSubst]
      have hcombined' : pureAddConstraints st.subst csExt sExt := by
        simpa only [csExt, sExt] using hcombined
      have hwSExt' : tWfs sExt := by
        simpa only [sExt] using hwSExt
      have hsubmapSExt' : s.submap sExt := by
        simpa only [sExt] using hsubmapSExt
      have hdomSExt' : sExt.domain = {k : Nat | k < st.nextUvar + tsExt.length} := by
        simpa only [sExt] using hdomSExt
      have hExtWalk' : ∀ n : Nat, n < tsExt.length →
          tWalkstar sExt (.uvar (st.nextUvar + n)) =
            holEl n (tsExt.map unconvertT) := by
        intro n hn
        simpa only [sExt] using hExtWalk n hn
      have hgroundExt' : ∀ uv : Nat, uv ∈ sExt.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sExt (.uvar uv)) := by
        intro uv huv
        simpa only [sExt] using hgroundExt uv huv
      have hlookRun : lookupStEx loc (ofString "variable") name ienv.infV st =
          (.success (tvs2, t2), st) :=
        (lookupStExSuccess loc (ofString "variable") name ienv.infV st
          (tvs2, t2) st).mpr ⟨hns, rfl⟩
      have huvarsRun : freshUvars (ε := Option Locs × MlString) tvs2 st =
          (.success uvars, st1) :=
        (nFreshUvarSuccess (ε := Option Locs × MlString) tvs2 st
          uvars st1).mpr ⟨rfl, rfl⟩
      have hrunVar : inferExpModel loc ienv (.var name) st =
          (.success (inferDeBruijnSubst uvars t2), st1) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨(tvs2, t2), st, hlookRun, ?_⟩
        rw [bindSuccess]
        refine ⟨uvars, st1, huvarsRun, ?_⟩
        exact (retSuccess (inferDeBruijnSubst uvars t2) st1
          (inferDeBruijnSubst uvars t2) st1).mpr ⟨rfl, rfl⟩
      have hsubFinal : subCompletion (numTvs localEnv) st1.nextUvar
          st.subst csExt sExt := by
        refine ⟨hcombined', ?_, ?_⟩
        · intro k hk
          have hklt : k < st.nextUvar + tsExt.length := by
            change k < st.nextUvar + tvs2 at hk
            omega
          have hmem : k ∈ sExt.domain := by
            rw [hdomSExt']
            exact hklt
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hgroundExt' uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hdomSt1 : st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa using hdomSt hk
        change k < st.nextUvar + tvs2
        omega
      have hdomSExtFinal : sExt.domain = {k : Nat | k < st1.nextUvar} := by
        change sExt.domain = {k : Nat | k < st.nextUvar + tvs2}
        rw [hdomSExt', hlenTsExt]
      have hcompatFinal : tCompat s sExt :=
        submapTCompat sExt s ⟨hwSExt', hsubmapSExt'⟩
      have hvalok := hienv.1
      unfold Flapjack.Compiler.Inference.Infer.ienvValOk
        Flapjack.NamespaceHOL.nsAll at hvalok
      have hns' : @nsLookup MlString MlString (Nat × InferT)
          (Infer.instDecidableEq_flapjack MlString)
          (Infer.instDecidableEq_flapjack MlString) ienv.infV name =
          some (tvs2, t2) := by
        have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
          (V := Nat × InferT)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Infer.instDecidableEq_flapjack MlString)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Infer.instDecidableEq_flapjack MlString) ienv.infV name
        rw [hns] at irrel
        exact irrel.symm
      have hcheckT2 : checkT tvs2 (fun k => k < st.nextUvar) t2 := by
        simpa using hvalok name (tvs2, t2) hns'
      have hcheckT2' : checkT subst'.length (fun k => k < st.nextUvar) t2 := by
        rw [hlenSubst]
        exact hcheckT2
      have hgroundSmall : ∀ n : Nat, n < st.nextUvar →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s (.uvar n)) := by
        intro n hn
        apply hgroundS
        rw [hdomS]
        exact hn
      have hshift : ∀ n : Nat, n < subst'.length →
          tWalkstar sExt (.uvar (n + st.nextUvar)) =
            tWalkstar s (holEl n subst') := by
        intro n hn
        have hnlt : n < tsExt.length := by
          simp [tsExt, hn]
        have hw := hExtWalk' n hnlt
        have hnMap : n < (tsExt.map unconvertT).length := by
          simpa [tsExt] using hn
        rw [show n + st.nextUvar = st.nextUvar + n from Nat.add_comm n _]
        rw [hw]
        rw [holEl_eq_getElem n (tsExt.map unconvertT) hnMap]
        have hmapGet : (tsExt.map unconvertT)[n]'hnMap =
            unconvertT (convertT (tWalkstar s (subst'[n]'hn))) := by
          simp [tsExt]
        rw [hmapGet]
        have hcheckNorm : checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s (subst'[n]'hn)) :=
          checkTWalkstar.1 (subst'[n]'hn) (numTvs localEnv) s
            ⟨hwS, hcheckSubst _ (List.getElem_mem hn), hgroundS⟩
        rw [checkTEmptyUnconvertConvertId _ (numTvs localEnv) hcheckNorm]
        rw [holEl_eq_getElem n subst' hn]
      have hwalkInfer := (tWalkstarInferDbSubst s sExt st.nextUvar subst'
        (numTvs localEnv) ⟨hsubmapSExt', hwSExt', hdomS, hgroundSmall,
          hshift⟩).1 t2 hcheckT2'
      have hshiftList : (List.range subst'.length).map
          (fun n => InferT.uvar (n + st.nextUvar)) = uvars := by
        simp only [uvars]
        rw [hlenSubst]
        apply List.map_congr_left
        intro n _
        exact congrArg InferT.uvar (Nat.add_comm n st.nextUvar)
      rw [hshiftList] at hwalkInfer
      have hconv2 := dbSubstInferSubstSwap3 t nfree s unargs ⟨hwS, hfreeT⟩
      have hmap : unargs.map (convertT ∘ tWalkstar s) = args := by
        change (args.map unconvertT).map (convertT ∘ tWalkstar s) = args
        rw [List.map_map]
        apply (map_eq_id _ args).mpr
        intro a ha
        have hfreeA : checkFreevars (numTvs localEnv) [] a = true :=
          (List.all_eq_true.mp free) a ha
        have hcheckA : checkT (numTvs localEnv) (fun _ => False)
            (unconvertT a) := checkFreevarsToCheckT (numTvs localEnv) a () hfreeA
        have hwalkA : tWalkstar s (unconvertT a) = unconvertT a :=
          tWalkstarNoVars (numTvs localEnv) (unconvertT a) s ⟨hwS, hcheckA⟩
        simp only [Function.comp_def, hwalkA]
        exact checkFreevarsEmptyConvertUnconvertId a (numTvs localEnv) hfreeA
      have hconvFinal : convertT (tWalkstar sExt (inferDeBruijnSubst uvars t2)) =
          deBruijnSubst 0 args t := by
        have hconv1 : convertT (tWalkstar sExt (inferDeBruijnSubst uvars t2)) =
            convertT (tWalkstar s (inferDeBruijnSubst unargs (unconvertT t))) :=
          congrArg convertT (hwalkInfer.symm.trans hwalkSubst.symm)
        rw [hconv1, hconv2, hmap]
      refine ⟨inferDeBruijnSubst uvars t2, st1, sExt, csExt, hrunVar,
        hsubFinal, hdomSt1, hdomSExtFinal, hcompatFinal, hconvFinal.symm⟩
    case refine_12 =>
      intro localEnv name body t1 t2 free h ih loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwS : tWfs s :=
        subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
          constraints s ⟨hwSt, hsub⟩
      have hgroundS : ∀ uv : Nat, uv ∈ s.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s (.uvar uv)) := by
        intro uv huv
        exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hExt := extendOneProps st s constraints (numTvs localEnv) t1
        ⟨hwSt, hwS, hsub.1, hgroundS, free, hdomS⟩
      dsimp only at hExt
      rcases hExt with ⟨hwS1, _hpureNew, hsubSS1, _hsubStS1, hcombined,
        hdomS1, hwalkS1, hgroundS1⟩
      let u : InferT := .uvar st.nextUvar
      let st1 : InferState := { st with nextUvar := st.nextUvar + 1 }
      let s1 : HolFiniteMapExact Nat InferT :=
        s.updateListEq [(st.nextUvar, unconvertT t1)]
      let cs1 : List (InferT × InferT) :=
        constraints ++ [(u, unconvertT t1)]
      let tenvEBind : TenvValExp := .bindName name 0 t1 localEnv
      let ienv' : Env := { ienv with infV := nsBind name (0, u) ienv.infV }
      have hnumBind : numTvs tenvEBind = numTvs localEnv := rfl
      have hrunFresh : freshUvar (ε := Option Locs × MlString) st =
          (.success u, st1) :=
        (freshUvarSuccess st u st1).mpr ⟨rfl, rfl⟩
      have hbase := ienvOkMore st.nextUvar st1.nextUvar ienv
        ⟨hienv, by
          change st.nextUvar ≤ st.nextUvar + 1
          omega⟩
      have huCheck : checkT 0 (fun k => k < st1.nextUvar) u := by
        rw [show u = InferT.uvar st.nextUvar from rfl, checkT_uvar]
        change st.nextUvar < st.nextUvar + 1
        omega
      have hVal1 := ienvValOk_nsBind (fun k => k < st1.nextUvar)
        ienv.infV name u ⟨hbase.1, huCheck⟩
      have hienv1 : ienvOk (fun k => k < st1.nextUvar) ienv' :=
        ⟨hVal1, hbase.2.1, hbase.2.2⟩
      have hwSt1 : tWfs st1.subst := hwSt
      have hdomSt1 : st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa using hdomSt hk
        change k < st.nextUvar + 1
        omega
      have hsub1 : subCompletion (numTvs tenvEBind) st1.nextUvar
          st1.subst cs1 s1 := by
        rw [hnumBind]
        refine ⟨?_, ?_, ?_⟩
        · simpa only [cs1, s1, st1, u] using hcombined
        · intro k hk
          have hlt : k < st.nextUvar + 1 := by simpa [st1] using hk
          have hmem : k ∈ s1.domain := by
            have hdom : s1.domain = {k : Nat | k < st.nextUvar + 1} := by
              simpa only [s1] using hdomS1
            rw [hdom]
            exact hlt
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hgroundS1 uv (by simpa [HolFiniteMapExact.domain, s1] using huv)
      have hdomS1' : s1.domain = {k : Nat | k < st1.nextUvar} := by
        change s1.domain = {k : Nat | k < st.nextUvar + 1}
        simpa only [s1] using hdomS1
      have hcompatS1 : tCompat s s1 :=
        submapTCompat s1 s ⟨hwS1, hsubSS1⟩
      have hdomSS1 : s.domain ⊆ s1.domain := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa [hdomS] using hk
        rw [hdomS1']
        change k < st.nextUvar + 1
        omega
      have hwalkU : unconvertT t1 = tWalkstar s1 u := by
        simpa only [s1, u] using hwalkS1.symm
      have hrel1 := envRelCompleteBindOne s1 s (numTvs localEnv) ienv tenv
        localEnv name t1 u hrel hcompatS1 hdomSS1 free hwalkU
      have hrel1' : envRelCompleteModel s1 ienv' tenv tenvEBind := by
        simpa only [ienv', tenvEBind] using hrel1
      obtain ⟨tBody, st2, s2, cs2, hrunBody, hsub2, hdomSt2, hdomS2,
        hcompatBody, hEqBody⟩ :=
        ih loc s1 ienv' st1 cs1 ⟨hienv1, hwSt1, hdomSt1, hsub1, hdomS1', hrel1'⟩
      have hsub2' : subCompletion (numTvs localEnv) st2.nextUvar
          st2.subst cs2 s2 := by
        simpa only [tenvEBind, hnumBind] using hsub2
      have hrunFn : inferExpModel loc ienv (.fn name body) st =
          (.success (InferT.app [u, tBody] 4), st2) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨u, st1, hrunFresh, ?_⟩
        rw [bindSuccess]
        refine ⟨tBody, st2, hrunBody, ?_⟩
        exact (retSuccess (InferT.app [u, tBody] 4) st2
          (InferT.app [u, tBody] 4) st2).mpr ⟨rfl, rfl⟩
      have hcompatFinal : tCompat s s2 :=
        tCompatTrans s s1 s2 ⟨hcompatS1, hcompatBody⟩
      have hwS2 : tWfs s2 := hcompatBody.2.1
      have hwalkU2 : tWalkstar s2 u = unconvertT t1 := by
        have h1 : tWalkstar s2 u = tWalkstar s2 (tWalkstar s1 u) :=
          (hcompatBody.2.2 u).symm
        rw [h1, ← hwalkU]
        exact tWalkstarNoVars (numTvs localEnv) (unconvertT t1) s2
          ⟨hwS2, checkFreevarsToCheckT (numTvs localEnv) t1 () free⟩
      have hconvU : convertT (tWalkstar s2 u) = t1 := by
        rw [hwalkU2]
        exact checkFreevarsEmptyConvertUnconvertId t1 (numTvs localEnv) free
      have hconvFinal : SemanticT.app [t1, t2] 4 =
          convertT (tWalkstar s2 (InferT.app [u, tBody] 4)) := by
        rw [convertT_walkstar_app_local s2 hwS2 [u, tBody] 4]
        simp only [List.map_cons, List.map_nil]
        rw [hconvU, ← hEqBody]
      refine ⟨InferT.app [u, tBody] 4, st2, s2, cs2, hrunFn, hsub2',
        hdomSt2, hdomS2, hcompatFinal, hconvFinal⟩
    case refine_17 =>
      intro localEnv name e1 e2 t1 t2 _hVal _hBody ihVal ihBody loc s ienv
        st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨t1Inf, st1, s1, cs1, hrun1, hsub1, hdomSt1, hdomS1,
        hcompat1, hEq1⟩ := ihVal loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt1 : tWfs st1.subst :=
        inferExpWfs.1 loc ienv e1 st st1 t1Inf ⟨hrun1, hwSt⟩
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hle1 := inferExpNextUvarMono.1 loc ienv e1 st st1 t1Inf hrun1
      have hdomIncl1 : s.domain ⊆ s1.domain := by
        intro k hk
        rw [hdomS] at hk
        rw [hdomS1]
        simp only [Set.mem_ofPred_eq] at hk ⊢
        omega
      have hcheckT1_0 : checkT 0 (fun k => k < st1.nextUvar) t1Inf :=
        inferExpCheckT.1 loc ienv e1 st st1 t1Inf ⟨hrun1, hienv.1⟩
      have hgroundS1 : ∀ uv : Nat, uv ∈ s1.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s1 (.uvar uv)) := by
        intro uv huv
        exact hsub1.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hcheckT1Num : checkT (numTvs localEnv)
          (fun k => k < st1.nextUvar) t1Inf := by
        have h := checkTMore2.1 t1Inf 0 (fun k => k < st1.nextUvar)
          hcheckT1_0 (numTvs localEnv)
        simpa using h
      have hdomPred : ∀ k : Nat, k < st1.nextUvar → k ∈ s1.domain := by
        intro k hk
        rw [hdomS1]
        exact hk
      have htDom := checkTMore5.1 t1Inf (fun k => k < st1.nextUvar)
        (numTvs localEnv) hcheckT1Num (fun k => k ∈ s1.domain) hdomPred
      have hcheckT1w : checkT (numTvs localEnv) (fun _ => False)
          (tWalkstar s1 t1Inf) :=
        checkTWalkstar.1 t1Inf (numTvs localEnv) s1 ⟨hwS1, htDom, hgroundS1⟩
      have hfreeT1 : checkFreevars (numTvs localEnv) [] t1 = true := by
        rw [hEq1]
        exact checkTToCheckFreevars (numTvs localEnv) (fun _ => False) _
          hcheckT1w
      have hwalkU : unconvertT t1 = tWalkstar s1 t1Inf := by
        rw [hEq1, checkTEmptyUnconvertConvertId _ (numTvs localEnv) hcheckT1w]
      have hbase := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
      let ienv' : Env :=
        { ienv with infV := nsOptBind name (0, t1Inf) ienv.infV }
      let localEnv' : TenvValExp := optBindName name 0 t1 localEnv
      have hienv1 : ienvOk (fun k => k < st1.nextUvar) ienv' := by
        cases name with
        | none => simpa [ienv', nsOptBind] using hbase
        | some nm =>
          have hVal := ienvValOk_nsBind (fun k => k < st1.nextUvar)
            ienv.infV nm t1Inf ⟨hbase.1, hcheckT1_0⟩
          exact ⟨hVal, hbase.2.1, hbase.2.2⟩
      have hrel1 : envRelCompleteModel s1 ienv' tenv localEnv' := by
        cases name with
        | none =>
          simpa [ienv', localEnv', nsOptBind, optBindName] using
            envRelCompleteTCompat s s1 ienv tenv localEnv
              ⟨hcompat1, hdomIncl1, hwS1, hrel⟩
        | some nm =>
          have hrelBind := envRelCompleteBindOne s1 s (numTvs localEnv)
            ienv tenv localEnv nm t1 t1Inf hrel hcompat1 hdomIncl1
            hfreeT1 hwalkU
          simpa [ienv', localEnv', nsOptBind, optBindName] using hrelBind
      have hnumBind : numTvs localEnv' = numTvs localEnv := by
        cases name with
        | none => rfl
        | some _ => rfl
      have hsub1' : subCompletion (numTvs localEnv') st1.nextUvar
          st1.subst cs1 s1 := by
        rw [hnumBind]
        exact hsub1
      obtain ⟨tBody, st2, s2, cs2, hrunBody, hsub2, hdomSt2, hdomS2,
        hcompat2, hEqBody⟩ :=
        ihBody loc s1 ienv' st1 cs1
          ⟨hienv1, hwSt1, hdomSt1, hsub1', hdomS1, hrel1⟩
      have hsub2' : subCompletion (numTvs localEnv) st2.nextUvar
          st2.subst cs2 s2 := by
        rw [← hnumBind]
        exact hsub2
      have hrunLet : inferExpModel loc ienv (.let_ name e1 e2) st =
          (.success tBody, st2) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨t1Inf, st1, hrun1, ?_⟩
        rw [bindSuccess]
        refine ⟨tBody, st2, hrunBody, ?_⟩
        exact (retSuccess tBody st2 tBody st2).mpr ⟨rfl, rfl⟩
      have hcompatFinal : tCompat s s2 :=
        tCompatTrans s s1 s2 ⟨hcompat1, hcompat2⟩
      refine ⟨tBody, st2, s2, cs2, hrunLet, hsub2', hdomSt2, hdomS2,
        hcompatFinal, hEqBody⟩
    case refine_13 =>
      intro localEnv op es ts t typed operator free ih loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨ts', st', s', cs', hrunEs, hsub', hdomSt', hdomS',
        hcompat', hEqTs⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt' : tWfs st'.subst :=
        inferExpWfs.2.1 loc ienv es st st' ts' ⟨hrunEs, hwSt⟩
      have hwS' : tWfs s' := hcompat'.2.1
      have hgroundS' : ∀ uv : Nat, uv ∈ s'.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s' (.uvar uv)) := by
        intro uv huv
        exact hsub'.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hcheckTs' : ∀ x ∈ ts'.map (tWalkstar s'),
          checkT (numTvs localEnv) (fun _ => False) x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hcheck0 : checkT 0 (fun k => k < st'.nextUvar) y :=
          inferExpCheckT.2.1 loc ienv es st st' ts' ⟨hrunEs, hienv.1⟩ y hy
        have hless := (checkTLess s' (numTvs localEnv)
          (fun k => k < st'.nextUvar)).1 y ⟨hwS', hgroundS', hcheck0⟩
        have hpred : (fun v : Nat => v < st'.nextUvar ∧ v ∉ s'.domain) =
            fun _ => False := by
          funext v
          have hv : v ∈ s'.domain ↔ v < st'.nextUvar := by
            rw [hdomS']
            simp
          simp [hv]
        rwa [hpred] at hless
      obtain ⟨tC, stC, sC, csC, hrunOp, hsubC, hcompatC, hdomStC,
        hdomSC, hEqT⟩ :=
        constrainOpComplete (numTvs localEnv) op ts t st' cs' s' ts' loc
          ⟨operator, hsub', hdomSt', hdomS', hwSt', hEqTs.symm,
            hcheckTs', free⟩
      have hrunApp : inferExpModel loc ienv (.app op es) st =
          (.success tC, stC) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨ts', st', hrunEs, ?_⟩
        rw [bindSuccess]
        refine ⟨tC, stC, hrunOp, ?_⟩
        exact (retSuccess tC stC tC stC).mpr ⟨rfl, rfl⟩
      have hcompatFinal : tCompat s sC :=
        tCompatTrans s s' sC ⟨hcompat', hcompatC⟩
      refine ⟨tC, stC, sC, csC, hrunApp, hsubC, hdomStC, hdomSC,
        hcompatFinal, hEqT⟩
    case refine_14 =>
      intro localEnv op e1 e2 _h1 _h2 ih1 ih2 loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨t1, st1, s1, cs1, hrun1, hsub1, hdomSt1, hdomS1,
        hcompat1, hEq1⟩ := ih1 loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt1 : tWfs st1.subst :=
        inferExpWfs.1 loc ienv e1 st st1 t1 ⟨hrun1, hwSt⟩
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hle1 := inferExpNextUvarMono.1 loc ienv e1 st st1 t1 hrun1
      have hienv1 := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
      have hdomIncl1 : s.domain ⊆ s1.domain := by
        intro k hk
        rw [hdomS] at hk
        rw [hdomS1]
        simp only [Set.mem_ofPred_eq] at hk ⊢
        omega
      have hrel1 := envRelCompleteTCompat s s1 ienv tenv localEnv
        ⟨hcompat1, hdomIncl1, hwS1, hrel⟩
      obtain ⟨t2, st2, s2, cs2, hrun2, hsub2, hdomSt2, hdomS2,
        hcompat2, hEq2⟩ := ih2 loc s1 ienv st1 cs1
          ⟨hienv1, hwSt1, hdomSt1, hsub1, hdomS1, hrel1⟩
      have hwSt2 : tWfs st2.subst :=
        inferExpWfs.1 loc ienv e2 st1 st2 t2 ⟨hrun2, hwSt1⟩
      have hcheck1_s1 := checkT_tWalkstar_exp_local loc ienv e1 st st1 t1
        (numTvs localEnv) cs1 s1 hrun1 hienv.1 hwSt hsub1 hdomS1
      have hconv1 : tWalkstar s1 t1 = .app [] 1 := by
        have h := congrArg unconvertT hEq1
        rw [checkTEmptyUnconvertConvertId (tWalkstar s1 t1)
          (numTvs localEnv) hcheck1_s1] at h
        simpa [unconvertT, unconvertTList] using h.symm
      have hwalk1 : tWalkstar s2 t1 = tWalkstar s2 (.app [] 1) := by
        have hstep := hcompat2.2.2 t1
        rw [← hstep, hconv1]
      obtain ⟨stA, s3, hadd1, hnuA, _hniA, hsub3, hdomS3S2, hdomStA,
        _hcomp3S2, hcompS2_3, hwStA, _hground3⟩ :=
        addConstraintCompletion loc (numTvs localEnv) st2 s2 cs2 t1 (.app [] 1)
          hwSt2 hsub2 hdomS2 hwalk1
      have hdomS3A : s3.domain = {k : Nat | k < stA.nextUvar} := by
        rw [hdomS3S2, hdomS2, hnuA]
      have hcheck2_s2 := checkT_tWalkstar_exp_local loc ienv e2 st1 st2 t2
        (numTvs localEnv) cs2 s2 hrun2 hienv1.1 hwSt1 hsub2 hdomS2
      have hconv2 : tWalkstar s2 t2 = .app [] 1 := by
        have h := congrArg unconvertT hEq2
        rw [checkTEmptyUnconvertConvertId (tWalkstar s2 t2)
          (numTvs localEnv) hcheck2_s2] at h
        simpa [unconvertT, unconvertTList] using h.symm
      have hwalk2 : tWalkstar s3 t2 = tWalkstar s3 (.app [] 1) := by
        have hstep := hcompS2_3.2.2 t2
        rw [← hstep, hconv2]
      obtain ⟨stB, s4, hadd2, hnuB, _hniB, hsub4, hdomS4S3, hdomStB,
        _hcomp4S3, hcompS3_4, hwStB, _hground4⟩ :=
        addConstraintCompletion loc (numTvs localEnv) stA s3 cs2 t2 (.app [] 1)
          hwStA hsub3 hdomS3A hwalk2
      have hrunLog : inferExpModel loc ienv (.log op e1 e2) st =
          (.success (InferT.app [] 1), stB) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨t1, st1, hrun1, ?_⟩
        rw [bindSuccess]
        refine ⟨t2, st2, hrun2, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stA, hadd1, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stB, hadd2, ?_⟩
        exact (retSuccess (InferT.app [] 1) stB (InferT.app [] 1) stB).mpr
          ⟨rfl, rfl⟩
      have hdomS4Final : s4.domain = {k : Nat | k < stB.nextUvar} := by
        rw [hdomS4S3, hdomS3A, hnuB]
      have hcompatS2 : tCompat s s2 :=
        tCompatTrans s s1 s2 ⟨hcompat1, hcompat2⟩
      have hcompatS3 : tCompat s s3 :=
        tCompatTrans s s2 s3 ⟨hcompatS2, hcompS2_3⟩
      have hcompatFinal : tCompat s s4 :=
        tCompatTrans s s3 s4 ⟨hcompatS3, hcompS3_4⟩
      have hwS4 : tWfs s4 := hcompS3_4.2.1
      have hconvFinal : SemanticT.app [] 1 =
          convertT (tWalkstar s4 (InferT.app [] 1)) :=
        (convertT_walkstar_appNil_local s4 hwS4 1).symm
      refine ⟨InferT.app [] 1, stB, s4, cs2, hrunLog, hsub4, hdomStB,
        hdomS4Final, hcompatFinal, hconvFinal⟩
    case refine_15 =>
      intro localEnv guard e2 e3 t hCond hThen hElse ihCond ihThen ihElse
        loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨t1, st1, s1, cs1, hrun1, hsub1, hdomSt1, hdomS1,
        hcompat1, hEq1⟩ := ihCond loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt1 : tWfs st1.subst :=
        inferExpWfs.1 loc ienv guard st st1 t1 ⟨hrun1, hwSt⟩
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hle1 := inferExpNextUvarMono.1 loc ienv guard st st1 t1 hrun1
      have hcheck1_s1 := checkT_tWalkstar_exp_local loc ienv guard st st1 t1
        (numTvs localEnv) cs1 s1 hrun1 hienv.1 hwSt hsub1 hdomS1
      have hconv1 : tWalkstar s1 t1 = .app [] 1 := by
        have h := congrArg unconvertT hEq1
        rw [checkTEmptyUnconvertConvertId (tWalkstar s1 t1)
          (numTvs localEnv) hcheck1_s1] at h
        simpa [unconvertT, unconvertTList] using h.symm
      have hwalkApp : tWalkstar s1 (.app [] 1) = .app [] 1 := by
        have h := (tWalkstarEqn1 s1 0 [] 1 hwS1).2
        simpa using h
      have hwalk1 : tWalkstar s1 t1 = tWalkstar s1 (.app [] 1) :=
        hconv1.trans hwalkApp.symm
      obtain ⟨stA, s2, hadd1, hnuA, _hniA, hsub2, hdomS2S1, hdomStA,
        _hcomp2S1, hcompS1_2, hwStA, _hground2⟩ :=
        addConstraintCompletion loc (numTvs localEnv) st1 s1 cs1 t1 (.app [] 1)
          hwSt1 hsub1 hdomS1 hwalk1
      have hdomS2' : s2.domain = {k : Nat | k < stA.nextUvar} := by
        rw [hdomS2S1, hdomS1, hnuA]
      have hleA : st.nextUvar ≤ stA.nextUvar := by
        rw [hnuA]
        exact hle1
      have hienvA := ienvOkMore st.nextUvar stA.nextUvar ienv ⟨hienv, hleA⟩
      have hc1 : tCompat s s2 := tCompatTrans s s1 s2 ⟨hcompat1, hcompS1_2⟩
      have hdomIncl2 : s.domain ⊆ s2.domain := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa [hdomS] using hk
        rw [hdomS2']
        simp only [Set.mem_ofPred_eq] at hk' ⊢
        omega
      have hrel2 := envRelCompleteTCompat s s2 ienv tenv localEnv
        ⟨hc1, hdomIncl2, hc1.2.1, hrel⟩
      obtain ⟨t2, stB, s3, cs3, hrun2, hsub3, hdomStB, hdomS3,
        hcompat2, hEq2⟩ := ihThen loc s2 ienv stA cs1
          ⟨hienvA, hwStA, hdomStA, hsub2, hdomS2', hrel2⟩
      have hwStB : tWfs stB.subst :=
        inferExpWfs.1 loc ienv e2 stA stB t2 ⟨hrun2, hwStA⟩
      have hle2 := inferExpNextUvarMono.1 loc ienv e2 stA stB t2 hrun2
      have hleB : st.nextUvar ≤ stB.nextUvar := le_trans hleA hle2
      have hienvB := ienvOkMore st.nextUvar stB.nextUvar ienv ⟨hienv, hleB⟩
      have hc2 : tCompat s s3 := tCompatTrans s s2 s3 ⟨hc1, hcompat2⟩
      have hdomIncl3 : s.domain ⊆ s3.domain := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa [hdomS] using hk
        rw [hdomS3]
        simp only [Set.mem_ofPred_eq] at hk' ⊢
        omega
      have hrel3 := envRelCompleteTCompat s s3 ienv tenv localEnv
        ⟨hc2, hdomIncl3, hc2.2.1, hrel⟩
      obtain ⟨t3, stC, s4, cs4, hrun3, hsub4, hdomStC, hdomS4,
        hcompat3, hEq3⟩ := ihElse loc s3 ienv stB cs3
          ⟨hienvB, hwStB, hdomStB, hsub3, hdomS3, hrel3⟩
      have hwStC : tWfs stC.subst :=
        inferExpWfs.1 loc ienv e3 stB stC t3 ⟨hrun3, hwStB⟩
      have hcheck2 := checkT_tWalkstar_exp_local loc ienv e2 stA stB t2
        (numTvs localEnv) cs3 s3 hrun2 hienvA.1 hwStA hsub3 hdomS3
      have hconv2 : tWalkstar s3 t2 = unconvertT t := by
        have h := congrArg unconvertT hEq2
        rw [checkTEmptyUnconvertConvertId (tWalkstar s3 t2)
          (numTvs localEnv) hcheck2] at h
        exact h.symm
      have hcheck3 := checkT_tWalkstar_exp_local loc ienv e3 stB stC t3
        (numTvs localEnv) cs4 s4 hrun3 hienvB.1 hwStB hsub4 hdomS4
      have hconv3 : tWalkstar s4 t3 = unconvertT t := by
        have h := congrArg unconvertT hEq3
        rw [checkTEmptyUnconvertConvertId (tWalkstar s4 t3)
          (numTvs localEnv) hcheck3] at h
        exact h.symm
      have hcheckUnconv : checkT (numTvs localEnv) (fun _ => False) (unconvertT t) := by
        rw [← hconv2]
        exact hcheck2
      have hstable : tWalkstar s4 (unconvertT t) = unconvertT t :=
        tWalkstarNoVars (numTvs localEnv) (unconvertT t) s4
          ⟨hcompat3.2.1, hcheckUnconv⟩
      have hwalk23 : tWalkstar s4 t2 = tWalkstar s4 t3 := by
        have h1 : tWalkstar s4 t2 = tWalkstar s4 (tWalkstar s3 t2) :=
          (hcompat3.2.2 t2).symm
        rw [h1, hconv2, hstable, ← hconv3]
      obtain ⟨stD, s5, hadd2, hnuD, _hniD, hsub5, hdomS5S4, hdomStD,
        _hcomp5S4, hcompS4_5, hwStD, _hground5⟩ :=
        addConstraintCompletion loc (numTvs localEnv) stC s4 cs4 t2 t3
          hwStC hsub4 hdomS4 hwalk23
      have hrunIf : inferExpModel loc ienv (.if_ guard e2 e3) st =
          (.success t2, stD) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨t1, st1, hrun1, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stA, hadd1, ?_⟩
        rw [bindSuccess]
        refine ⟨t2, stB, hrun2, ?_⟩
        rw [bindSuccess]
        refine ⟨t3, stC, hrun3, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stD, hadd2, ?_⟩
        exact (retSuccess t2 stD t2 stD).mpr ⟨rfl, rfl⟩
      have hdomS5Final : s5.domain = {k : Nat | k < stD.nextUvar} := by
        rw [hdomS5S4, hdomS4, hnuD]
      have hc3 : tCompat s s4 := tCompatTrans s s3 s4 ⟨hc2, hcompat3⟩
      have hcompatFinal : tCompat s s5 :=
        tCompatTrans s s4 s5 ⟨hc3, hcompS4_5⟩
      have hwalk4 : tWalkstar s4 t2 = unconvertT t := by
        rw [hwalk23, hconv3]
      have hwalk5 : tWalkstar s5 t2 = unconvertT t := by
        have h1 : tWalkstar s5 t2 = tWalkstar s5 (tWalkstar s4 t2) :=
          (hcompS4_5.2.2 t2).symm
        rw [h1, hwalk4]
        exact tWalkstarNoVars (numTvs localEnv) (unconvertT t) s5
          ⟨hcompS4_5.2.1, hcheckUnconv⟩
      have hconvFinal : t = convertT (tWalkstar s5 t2) := by
        rw [hwalk5, hconv2.symm]
        exact hEq2
      refine ⟨t2, stD, s5, cs4, hrunIf, hsub5, hdomStD, hdomS5Final,
        hcompatFinal, hconvFinal⟩
    case refine_8 =>
      intro localEnv e clauses t typed nonempty branches ih ihBranches loc s
        ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨t1, st1, s1, cs1, hrunE, hsub1, hdomSt1, hdomS1,
        hcompat1, hEq1⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt1 : tWfs st1.subst :=
        inferExpWfs.1 loc ienv e st st1 t1 ⟨hrunE, hwSt⟩
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hle1 := inferExpNextUvarMono.1 loc ienv e st st1 t1 hrunE
      have hdomIncl1 : s.domain ⊆ s1.domain := by
        intro k hk
        rw [hdomS] at hk
        rw [hdomS1]
        simp only [Set.mem_ofPred_eq] at hk ⊢
        omega
      have hrel1 := envRelCompleteTCompat s s1 ienv tenv localEnv
        ⟨hcompat1, hdomIncl1, hwS1, hrel⟩
      have hcheck1 := checkT_tWalkstar_exp_local loc ienv e st st1 t1
        (numTvs localEnv) cs1 s1 hrunE hienv.1 hwSt hsub1 hdomS1
      have hunc2 : unconvertT t = tWalkstar s1 t1 := by
        have h := congrArg unconvertT hEq1
        rw [checkTEmptyUnconvertConvertId (tWalkstar s1 t1)
          (numTvs localEnv) hcheck1] at h
        exact h
      have hwalkApp : tWalkstar s1 (InferT.app [] 3) = .app [] 3 := by
        have h := (tWalkstarEqn1 s1 0 [] 3 hwS1).2
        simpa using h
      have hunc1 : unconvertT (SemanticT.app [] 3) =
          tWalkstar s1 (InferT.app [] 3) := by
        rw [hwalkApp]
        simp [unconvertT, unconvertTList]
      obtain ⟨stOut, sOut, csOut, hrunPes, hsubOut, hdomStOut, hdomSOut,
        hcompOut⟩ :=
        inferPesComplete clauses st1 cs1 s1 st.nextUvar ienv tenv localEnv
          (SemanticT.app [] 3) t (InferT.app [] 3) t1 loc
          ⟨nonempty, hienv, hle1, hwSt1, hrel1, ihBranches,
            hsub1, hdomSt1, hdomS1, hunc1, hunc2⟩
      have hrunHandle : inferExpModel loc ienv (.handle e clauses) st =
          (.success t1, stOut) := by
        simp only [inferExpModel, nonempty, ↓reduceIte]
        rw [bindSuccess]
        refine ⟨t1, st1, hrunE, ?_⟩
        rw [bindSuccess]
        refine ⟨(), stOut, hrunPes, ?_⟩
        exact (retSuccess t1 stOut t1 stOut).mpr ⟨rfl, rfl⟩
      have hwalkEq : tWalkstar sOut t1 = tWalkstar s1 t1 := by
        have h1 := hcompOut.2.2 t1
        have h2 := tWalkstarNoVars (numTvs localEnv) (tWalkstar s1 t1)
          sOut ⟨hcompOut.2.1, hcheck1⟩
        exact h1.symm.trans h2
      have hconvFinal : t = convertT (tWalkstar sOut t1) := by
        rw [hwalkEq]
        exact hEq1
      have hcompatFinal : tCompat s sOut :=
        tCompatTrans s s1 sOut ⟨hcompat1, hcompOut⟩
      refine ⟨t1, stOut, sOut, csOut, hrunHandle, hsubOut, hdomStOut,
        hdomSOut, hcompatFinal, hconvFinal⟩
    case refine_16 =>
      intro localEnv e clauses t1 t2 typed nonempty branches ih ihBranches
        loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨tScrut, st1, s1, cs1, hrunE, hsub1, hdomSt1, hdomS1,
        hcompat1, hEq1⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt1 : tWfs st1.subst :=
        inferExpWfs.1 loc ienv e st st1 tScrut ⟨hrunE, hwSt⟩
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hle1 := inferExpNextUvarMono.1 loc ienv e st st1 tScrut hrunE
      have hcheckScrut := checkT_tWalkstar_exp_local loc ienv e st st1 tScrut
        (numTvs localEnv) cs1 s1 hrunE hienv.1 hwSt hsub1 hdomS1
      have hconvScrut : unconvertT t1 = tWalkstar s1 tScrut := by
        have h := congrArg unconvertT hEq1
        rw [checkTEmptyUnconvertConvertId (tWalkstar s1 tScrut)
          (numTvs localEnv) hcheckScrut] at h
        exact h
      have hinfT := hrel.1
      have hinfC := hrel.2.1
      have hctor : tenvCtorOk tenv.c := by
        rw [← hinfC]
        exact hienv.2.1
      have habbrev : tenvAbbrevOk tenv.t := by
        rw [← hinfT]
        exact hienv.2.2
      cases clauses with
      | nil => exact absurd rfl nonempty
      | cons pair rest =>
        rcases pair with ⟨p, body⟩
        obtain ⟨bindings, hnodup, htypeP, _htypeBody, hbodyComplete⟩ :=
          ihBranches (p, body) (by simp)
        obtain ⟨tPat, nb, stP, sP, csP, hrunPat, hsubP, hdomStP, hdomSP,
          hcompat1P, hsimpP, _hconvPat⟩ :=
          inferPComplete.1 (numTvs localEnv) tenv p t1 bindings htypeP
            loc s1 ienv st1 cs1
            ⟨hctor, hinfC, hinfT, habbrev, hwSt1, hsub1, hdomSt1, hdomS1⟩
        have hle1P : st1.nextUvar ≤ stP.nextUvar :=
          inferPatternNextUvarMono.1 loc ienv p st1 tPat nb stP hrunPat
        have hwStP : tWfs stP.subst :=
          inferPatternWfs.1 loc ienv p st1 tPat nb stP ⟨hwSt1, hrunPat⟩
        have hcompatSP : tCompat s sP :=
          tCompatTrans s s1 sP ⟨hcompat1, hcompat1P⟩
        have hdomSPrel : s.domain ⊆ sP.domain := by
          intro k hk
          have hk' : k < st.nextUvar := by simpa [hdomS] using hk
          rw [hdomSP]
          simp only [Set.mem_ofPred_eq] at hk' ⊢
          omega
        let mappedNb : List (MlString × (Nat × InferT)) := nb.map
          (fun entry : MlString × InferT => (entry.1, ((0 : Nat), entry.2)))
        let ienvBody : Env :=
          { ienv with infV := nsAppend (alistToNs mappedNb) ienv.infV }
        have hienvP := ienvOkMore st.nextUvar stP.nextUvar ienv
          ⟨hienv, le_trans hle1 hle1P⟩
        have hpatChecksAll :=
          (inferPatternCheckT.1 loc ienv p st1 tPat nb stP hrunPat).1
        have hValBody := ienvValOk_nsAppendBindings
          (fun k => k < stP.nextUvar) ienv.infV nb
          ⟨hienvP.1, hpatChecksAll⟩
        have hienvBody : ienvOk (fun k => k < stP.nextUvar) ienvBody := by
          refine ⟨?_, hienvP.2.1, hienvP.2.2⟩
          simpa [ienvBody, mappedNb] using hValBody
        have hrelP := envRelCompleteBindList sP s (numTvs localEnv) ienv
          tenv localEnv bindings nb hrel hcompatSP hdomSPrel hsimpP
        have hrelP' : envRelCompleteModel sP ienvBody tenv
            (bindVarList 0 bindings localEnv) := by
          simpa [ienvBody, mappedNb] using hrelP
        have hsubP' : subCompletion
            (numTvs (bindVarList 0 bindings localEnv))
            stP.nextUvar stP.subst csP sP := by
          rw [Flapjack.TypeSysProps.numTvsBindVarList]
          exact hsubP
        obtain ⟨tBody, stQ, sQ, csQ, hrunB, hsubQ, hdomStQ, hdomSQ,
          _hcompQ, hEqB⟩ :=
          hbodyComplete loc sP ienvBody stP csP
            ⟨hienvBody, hwStP, hdomStP, hsubP', hdomSP, hrelP'⟩
        have hwStQ : tWfs stQ.subst :=
          inferExpWfs.1 loc ienvBody body stP stQ tBody ⟨hrunB, hwStP⟩
        have hwSQ : tWfs sQ :=
          subCompletionWfs (numTvs localEnv) stQ.nextUvar stQ.subst
            csQ sQ ⟨hwStQ, hsubQ⟩
        have hcheckBRun :=
          inferExpCheckT.1 loc ienvBody body stP stQ tBody
            ⟨hrunB, hienvBody.1⟩
        have hgroundQ : ∀ uv : Nat, uv ∈ sQ.domain →
            checkT (numTvs localEnv) (fun _ => False)
              (tWalkstar sQ (.uvar uv)) := by
          intro uv huv
          exact hsubQ.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
        have hcheckBWalk : checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sQ tBody) := by
          have hless := (checkTLess sQ (numTvs localEnv)
            (fun k => k < stQ.nextUvar)).1 tBody ⟨hwSQ, hgroundQ, hcheckBRun⟩
          have hpred : (fun v : Nat => v < stQ.nextUvar ∧ v ∉ sQ.domain) =
              fun _ => False := by
            funext v
            have hv : v ∈ sQ.domain ↔ v < stQ.nextUvar := by
              rw [hdomSQ]
              simp
            simp [hv]
          rwa [hpred] at hless
        have hfreeOut : checkFreevars (numTvs localEnv) [] t2 = true := by
          rw [hEqB]
          exact checkTToCheckFreevars (numTvs localEnv) (fun _ => False) _
            hcheckBWalk
        have hgroundS1 : ∀ uv : Nat, uv ∈ s1.domain →
            checkT (numTvs localEnv) (fun _ => False)
              (tWalkstar s1 (.uvar uv)) := by
          intro uv huv
          exact hsub1.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
        have hExt := extendOneProps st1 s1 cs1 (numTvs localEnv) t2
          ⟨hwSt1, hwS1, hsub1.1, hgroundS1, hfreeOut, hdomS1⟩
        dsimp only at hExt
        rcases hExt with ⟨hwS2, _hpureNew, hsubSS2, _hsubStS2, hcombined,
          hdomS2, hwalkS2, hgroundS2⟩
        let u : InferT := .uvar st1.nextUvar
        let st2 : InferState := { st1 with nextUvar := st1.nextUvar + 1 }
        let s2 : HolFiniteMapExact Nat InferT :=
          s1.updateListEq [(st1.nextUvar, unconvertT t2)]
        let cs2 : List (InferT × InferT) :=
          cs1 ++ [(u, unconvertT t2)]
        have hrunFresh : freshUvar (ε := Option Locs × MlString) st1 =
            (.success u, st2) :=
          (freshUvarSuccess st1 u st2).mpr ⟨rfl, rfl⟩
        have hwS2' : tWfs s2 := by simpa only [s2] using hwS2
        have hsubSS2' : s1.submap s2 := by simpa only [s2] using hsubSS2
        have hcombined' : pureAddConstraints st1.subst cs2 s2 := by
          simpa only [cs2, s2] using hcombined
        have hdomS2Final : s2.domain = {k : Nat | k < st2.nextUvar} := by
          change s2.domain = {k : Nat | k < st1.nextUvar + 1}
          simpa only [s2] using hdomS2
        have hwalkS2' : tWalkstar s2 u = unconvertT t2 := by
          simpa only [s2, u] using hwalkS2
        have hgroundS2' : ∀ uv : Nat, uv ∈ s2.domain →
            checkT (numTvs localEnv) (fun _ => False)
              (tWalkstar s2 (.uvar uv)) := by
          intro uv huv
          simpa only [s2] using hgroundS2 uv huv
        have hsub2' : subCompletion (numTvs localEnv) st2.nextUvar
            st2.subst cs2 s2 := by
          refine ⟨hcombined', ?_, ?_⟩
          · intro k hk
            have hmem : k ∈ s2.domain := by
              rw [hdomS2Final]
              exact hk
            simpa [HolFiniteMapExact.domain] using hmem
          · intro uv huv
            exact hgroundS2' uv (by simpa [HolFiniteMapExact.domain] using huv)
        have hdomSt2' : st2.subst.domain ⊆ {k : Nat | k < st2.nextUvar} := by
          intro k hk
          have hk' : k < st1.nextUvar := by simpa using hdomSt1 hk
          change k < st1.nextUvar + 1
          omega
        have hcompatS2 : tCompat s s2 :=
          tCompatTrans s s1 s2 ⟨hcompat1, submapTCompat s2 s1 ⟨hwS2', hsubSS2'⟩⟩
        have hdomIncl2 : s.domain ⊆ s2.domain := by
          intro k hk
          have hk' : k < st.nextUvar := by simpa [hdomS] using hk
          rw [hdomS2Final]
          change k < st1.nextUvar + 1
          omega
        have hrel2 := envRelCompleteTCompat s s2 ienv tenv localEnv
          ⟨hcompatS2, hdomIncl2, hwS2', hrel⟩
        have hle2u : st.nextUvar ≤ st2.nextUvar := by
          change st.nextUvar ≤ st1.nextUvar + 1
          omega
        have hwalkScrut2 : tWalkstar s2 tScrut = tWalkstar s1 tScrut :=
          walkstar_eq_of_compat_closed (numTvs localEnv) s1 s2 tScrut
            (submapTCompat s2 s1 ⟨hwS2', hsubSS2'⟩) hwS2' hcheckScrut
        have hunc1Final : unconvertT t1 = tWalkstar s2 tScrut := by
          rw [hconvScrut, hwalkScrut2]
        obtain ⟨stOut, sOut, csOut, hrunPes, hsubOut, hdomStOut, hdomSOut,
          hcompOut⟩ :=
          inferPesComplete ((p, body) :: rest) st2 cs2 s2 st.nextUvar ienv
            tenv localEnv t1 t2 tScrut u loc
            ⟨nonempty, hienv, hle2u, by simpa [st2] using hwSt1, hrel2,
              ihBranches, hsub2', hdomSt2', hdomS2Final, hunc1Final,
              hwalkS2'.symm⟩
        have hne : ((p, body) :: rest) ≠ [] := by simp
        have hrunMat : inferExpModel loc ienv (.mat e ((p, body) :: rest)) st =
            (.success u, stOut) := by
          simp only [inferExpModel, hne, ↓reduceIte]
          rw [bindSuccess]
          refine ⟨tScrut, st1, hrunE, ?_⟩
          rw [bindSuccess]
          refine ⟨u, st2, hrunFresh, ?_⟩
          rw [bindSuccess]
          refine ⟨(), stOut, hrunPes, ?_⟩
          exact (retSuccess u stOut u stOut).mpr ⟨rfl, rfl⟩
        have hcompatFinal : tCompat s sOut :=
          tCompatTrans s s2 sOut ⟨hcompatS2, hcompOut⟩
        have hwalkOut : tWalkstar sOut u = unconvertT t2 := by
          have h1 : tWalkstar sOut u = tWalkstar sOut (tWalkstar s2 u) :=
            (hcompOut.2.2 u).symm
          rw [h1, hwalkS2']
          exact tWalkstarNoVars (numTvs localEnv) (unconvertT t2) sOut
            ⟨hcompOut.2.1, checkFreevarsToCheckT (numTvs localEnv) t2 () hfreeOut⟩
        have hconvFinal : t2 = convertT (tWalkstar sOut u) := by
          rw [hwalkOut]
          exact (checkFreevarsEmptyConvertUnconvertId t2 (numTvs localEnv)
            hfreeOut).symm
        refine ⟨u, stOut, sOut, csOut, hrunMat, hsubOut, hdomStOut,
          hdomSOut, hcompatFinal, hconvFinal⟩
    case refine_9 =>
      intro localEnv name es params id args types free arity typed lookup ih
        loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      obtain ⟨tsIH, st1, s1, cs1, hrunEs, hsub1, hdomSt1, hdomS1,
        hcompat1, hEqTs⟩ := ih loc s ienv st constraints
          ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hwSt1 : tWfs st1.subst :=
        inferExpWfs.2.1 loc ienv es st st1 tsIH ⟨hrunEs, hwSt⟩
      have hwS1 : tWfs s1 := hcompat1.2.1
      have hgroundS1 : ∀ uv : Nat, uv ∈ s1.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s1 (.uvar uv)) := by
        intro uv huv
        exact hsub1.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hcheckArgs : ∀ x ∈ args, checkFreevars (numTvs localEnv) [] x = true :=
        List.all_eq_true.mp free
      have hExt := extendMultiProps st1 cs1 s1 args (numTvs localEnv)
        ⟨hwSt1, hwS1, hsub1.1, hgroundS1, hcheckArgs, hdomS1⟩
      dsimp only at hExt
      rcases hExt with ⟨hExtPureS1_, hExtPureSt1_, hExtWfs_, hExtSubmapS1_,
        hExtSubmapSt1_, hExtDom_, hExtWalk_, hExtGround_⟩
      let tys : List Nat :=
        (List.range args.length).map (fun i => st1.nextUvar + i)
      let targs : List InferT := args.map unconvertT
      let fresh : List InferT := tys.map InferT.uvar
      let constraintsExt : List (InferT × InferT) := fresh.zip targs
      let sExt : HolFiniteMapExact Nat InferT := s1.updateListEq (tys.zip targs)
      have hExtPureS1 : pureAddConstraints s1 constraintsExt sExt := by
        simpa only [constraintsExt, fresh, targs, tys, sExt] using hExtPureS1_
      have hExtPureSt1 : pureAddConstraints st1.subst
          (cs1 ++ constraintsExt) sExt := by
        simpa only [constraintsExt, fresh, targs, tys, sExt] using hExtPureSt1_
      have hExtWfs : tWfs sExt := by
        simpa only [sExt, tys, targs] using hExtWfs_
      have hExtSubmapS1 : s1.submap sExt := by
        simpa only [sExt, tys, targs] using hExtSubmapS1_
      have hExtSubmapSt1 : st1.subst.submap sExt := by
        simpa only [sExt, tys, targs] using hExtSubmapSt1_
      have hExtDom : sExt.domain = {k : Nat | k < st1.nextUvar + args.length} := by
        simpa only [sExt, tys, targs] using hExtDom_
      have hExtWalk : ∀ n : Nat, n < args.length →
          tWalkstar sExt (.uvar (st1.nextUvar + n)) = holEl n targs := by
        intro n hn
        simpa only [sExt, tys, targs] using hExtWalk_ n hn
      have hExtGround : ∀ uv : Nat, uv ∈ sExt.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sExt (.uvar uv)) := by
        intro uv huv
        simpa only [sExt, tys, targs] using hExtGround_ uv huv
      let expected : List InferT :=
        types.map (inferTypeSubst (params.zip fresh))
      let constraintsAct : List (InferT × InferT) := tsIH.zip expected
      have hLenTypes : types.length = tsIH.length := by
        simpa using congrArg List.length hEqTs
      have hLen : tsIH.length = expected.length := by
        have hExp : expected.length = types.length := by simp [expected]
        omega
      have hlookI : nsLookup ienv.infC name = some (params, types, id) := by
        rw [hrel.2.1]
        exact lookup
      have hctorTenv : tenvCtorOk tenv.c := by
        rw [← hrel.2.1]
        exact hienv.2.1
      have hlookForCtor : @nsLookup MlString MlString
          (List MlString × List SemanticT × TypeIdent)
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          tenv.c name = some (params, types, id) := by
        have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
          (V := List MlString × List SemanticT × TypeIdent)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString) tenv.c name
        rw [lookup] at irrel
        exact irrel.symm
      have hfreeTypesAll : types.all (checkFreevars 0 params) = true :=
        Flapjack.TypeSysProps.tenvCtorOk_lookup tenv.c name params types id
          ⟨hctorTenv, hlookForCtor⟩
      have hcheckListIH : ∀ t ∈ tsIH,
          checkT 0 (fun k => k < st1.nextUvar) t :=
        inferExpCheckT.2.1 loc ienv es st st1 tsIH ⟨hrunEs, hienv.1⟩
      have hcheckNormIH : ∀ t ∈ tsIH,
          checkT (numTvs localEnv) (fun _ => False) (tWalkstar s1 t) := by
        intro y hy
        have hcheck0 := hcheckListIH y hy
        have hless := (checkTLess s1 (numTvs localEnv)
          (fun k => k < st1.nextUvar)).1 y ⟨hwS1, hgroundS1, hcheck0⟩
        have hpred : (fun v : Nat => v < st1.nextUvar ∧ v ∉ s1.domain) =
            fun _ => False := by
          funext v
          have hv : v ∈ s1.domain ↔ v < st1.nextUvar := by
            rw [hdomS1]
            simp
          simp [hv]
        rwa [hpred] at hless
      have hCompatS1SExt : tCompat s1 sExt :=
        (pureAddConstraintsSuccess s1 constraintsExt sExt
          ⟨hwS1, hExtPureS1⟩).2.2.1
      have hfreshParams : fresh = (List.range params.length).map
          (fun k => InferT.uvar (st1.nextUvar + k)) := by
        simp [fresh, tys, List.map_map, Function.comp_def, arity]
      have hwalkFresh : (List.range params.length).map
          (fun n => tWalkstar sExt (.uvar (st1.nextUvar + n))) = targs := by
        apply List.ext_getElem
        · simp [targs, arity]
        · intro n hn1 hn2
          have hnArgs : n < args.length := by
            simp only [List.length_map, List.length_range] at hn1
            omega
          have hnTargs : n < targs.length := by simpa [targs] using hnArgs
          have hleft : ((List.range params.length).map
              (fun n => tWalkstar sExt (.uvar (st1.nextUvar + n))))[n] =
              holEl n targs := by
            simp only [List.getElem_map, List.getElem_range]
            exact hExtWalk n hnArgs
          rw [hleft]
          exact holEl_eq_getElem n targs hnTargs
      have hpoint : ∀ (i : Nat) (hi : i < tsIH.length) (hiExp : i < expected.length),
          tWalkstar sExt (tsIH.get ⟨i, hi⟩) =
            tWalkstar sExt (expected.get ⟨i, hiExp⟩) := by
        intro i hi hiExp
        have hiTypes : i < types.length := by omega
        let u : SemanticT := types.get ⟨i, hiTypes⟩
        have huMem : u ∈ types := List.getElem_mem hiTypes
        have hfreeU0 : checkFreevars 0 params u = true :=
          (List.all_eq_true.mp hfreeTypesAll) u huMem
        have hfreeU : checkFreevars (numTvs localEnv) params u = true :=
          Flapjack.TypeSysProps.checkFreevarsAdd 0 params u hfreeU0
            (numTvs localEnv) (Nat.zero_le _)
        have hExpectedGet : expected.get ⟨i, hiExp⟩ =
            inferTypeSubst (params.zip fresh) u := by
          simp [expected, u, List.get_eq_getElem, List.getElem_map]
        have hArgsCheck : ∀ x ∈ targs,
            checkT (numTvs localEnv) (fun _ => False) x := by
          intro x hx
          change x ∈ args.map unconvertT at hx
          rcases List.mem_map.mp hx with ⟨arg, harg, rfl⟩
          have hfreeArg : checkFreevars (numTvs localEnv) [] arg = true :=
            hcheckArgs arg harg
          exact checkFreevarsToCheckT (numTvs localEnv) arg () hfreeArg
        have hTargsLen : targs.length = params.length := by
          simp [targs, arity]
        have hcheckNorm : checkT (numTvs localEnv) (fun _ => False)
            (inferTypeSubst (params.zip targs) u) :=
          (inferTypeSubstCheckTLess targs params (numTvs localEnv)
            ⟨hTargsLen, hArgsCheck⟩).1 u hfreeU
        have hwalkExpected : tWalkstar sExt
            (inferTypeSubst (params.zip fresh) u) =
            inferTypeSubst (params.zip targs) u := by
          rw [hfreshParams]
          rw [substInferSubstSwap.1 u params sExt st1.nextUvar hExtWfs]
          rw [hwalkFresh]
        have hTargsMap : targs.map convertT = args := by
          calc
            targs.map convertT = args.map (fun a => convertT (unconvertT a)) := by
              simp only [targs, List.map_map]
              rfl
            _ = args := by
              apply (map_eq_id _ args).mpr
              intro a ha
              exact checkFreevarsEmptyConvertUnconvertId a (numTvs localEnv)
                (hcheckArgs a ha)
        have hconvExpected : convertT
            (tWalkstar sExt (expected.get ⟨i, hiExp⟩)) =
            typeSubst (typeSubstMap (params.zip args)) u := by
          rw [hExpectedGet, hwalkExpected]
          rw [convertTSubst.1 u params targs
            ⟨by simp [targs, arity], hfreeU0⟩]
          rw [hTargsMap, Flapjack.TypeSysProps.alistToFmapEqTypeSubstMap]
        have hconvActualIH : convertT (tWalkstar s1 (tsIH.get ⟨i, hi⟩)) =
            typeSubst (typeSubstMap (params.zip args)) u := by
          have hget? := congrArg (fun l : List SemanticT => l[i]?) hEqTs
          rw [List.getElem?_map, List.getElem?_map] at hget?
          simp only [List.getElem?_eq_getElem hiTypes,
            List.getElem?_eq_getElem hi, Option.map_some,
            Option.some.injEq] at hget?
          have htsGet : tsIH.get ⟨i, hi⟩ = tsIH[i] := rfl
          rw [htsGet]
          exact hget?.symm
        have hcheckActualIH := hcheckNormIH (tsIH.get ⟨i, hi⟩) (by simp)
        have hwalkActualEq : tWalkstar sExt (tsIH.get ⟨i, hi⟩) =
            tWalkstar s1 (tsIH.get ⟨i, hi⟩) := by
          have h1 := tWalkstarNoVars (numTvs localEnv)
            (tWalkstar s1 (tsIH.get ⟨i, hi⟩)) sExt
            ⟨hExtWfs, hcheckActualIH⟩
          have h2 := hCompatS1SExt.2.2 (tsIH.get ⟨i, hi⟩)
          exact h2.symm.trans h1
        have hcheckActualExt : checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sExt (tsIH.get ⟨i, hi⟩)) := by
          rw [hwalkActualEq]
          exact hcheckActualIH
        have hwalkExpectedVal : tWalkstar sExt (expected.get ⟨i, hiExp⟩) =
            inferTypeSubst (params.zip targs) u := by
          rw [hExpectedGet, hwalkExpected]
        have hcheckExpectedExt : checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sExt (expected.get ⟨i, hiExp⟩)) := by
          rw [hwalkExpectedVal]
          exact hcheckNorm
        have hconvWalkActual : convertT (tWalkstar sExt (tsIH.get ⟨i, hi⟩)) =
            typeSubst (typeSubstMap (params.zip args)) u := by
          rw [hwalkActualEq, hconvActualIH]
        have hconvWalkEq : convertT (tWalkstar sExt (tsIH.get ⟨i, hi⟩)) =
            convertT (tWalkstar sExt (expected.get ⟨i, hiExp⟩)) :=
          hconvWalkActual.trans hconvExpected.symm
        exact convertBiRemove _ _ (numTvs localEnv) (numTvs localEnv)
          ⟨hconvWalkEq, hcheckActualExt, hcheckExpectedExt⟩
      have hIgnoreAct : pureAddConstraints sExt constraintsAct sExt := by
        refine pureAddConstraintsIgnore sExt constraintsAct ⟨hExtWfs, ?_⟩
        intro pr hmem
        exact forall_mem_zip_local (r := fun p : InferT × InferT =>
          tWalkstar sExt p.1 = tWalkstar sExt p.2) hpoint pr hmem
      have hCombined : pureAddConstraints st1.subst
          ((cs1 ++ constraintsExt) ++ constraintsAct) sExt :=
        (pureAddConstraintsAppend st1.subst (cs1 ++ constraintsExt) sExt
          constraintsAct).mpr ⟨sExt, hExtPureSt1, hIgnoreAct⟩
      obtain ⟨si, hSwapped, hCompatSiSExt, hCompatSExtSi⟩ :=
        pureAddConstraintsSwap st1.subst (cs1 ++ constraintsExt) constraintsAct
          sExt ⟨hwSt1, hCombined⟩
      rcases (pureAddConstraintsAppend st1.subst constraintsAct si
          (cs1 ++ constraintsExt)).mp hSwapped with ⟨mid, hActMid, hRest⟩
      let st2 : InferState := { st1 with nextUvar := st1.nextUvar + params.length }
      let stFinal : InferState := { st2 with subst := mid }
      have hwMid : tWfs mid :=
        pureAddConstraintsWfs st1.subst constraintsAct mid ⟨hActMid, hwSt1⟩
      have hwSi : tWfs si :=
        pureAddConstraintsWfs mid (cs1 ++ constraintsExt) si ⟨hRest, hwMid⟩
      have hMidSub : mid.submap si :=
        (pureAddConstraintsSuccess mid (cs1 ++ constraintsExt) si
          ⟨hwMid, hRest⟩).1
      have hBi := tCompatBiGround sExt (numTvs localEnv) si
        ⟨hExtGround, hCompatSExtSi, hCompatSiSExt⟩
      have hdomSi : si.domain = {k : Nat | k < stFinal.nextUvar} := by
        rw [← hBi.2.1, hExtDom]
        have hnu : stFinal.nextUvar = st1.nextUvar + args.length := by
          simp [stFinal, st2, arity]
        rw [hnu]
      have hCompatS1Si : tCompat s1 si :=
        tCompatTrans s1 sExt si ⟨hCompatS1SExt, hCompatSExtSi⟩
      have hcompatFinal : tCompat s si :=
        tCompatTrans s s1 si ⟨hcompat1, hCompatS1Si⟩
      have hfreeArgsEq : args = fresh.map (fun x => convertT (tWalkstar si x)) := by
        apply List.ext_getElem
        · simp [fresh, tys]
        · intro i hiArgs hiFresh
          rw [List.getElem_map]
          have hiFreshLen : i < fresh.length := by simpa using hiFresh
          have hfreshGet : fresh[i] = InferT.uvar (st1.nextUvar + i) := by
            simp [fresh, tys, List.getElem_map]
          rw [hfreshGet]
          have hwalkSi : tWalkstar si (.uvar (st1.nextUvar + i)) =
              tWalkstar sExt (.uvar (st1.nextUvar + i)) :=
            (hBi.2.2.1 (.uvar (st1.nextUvar + i))).symm
          rw [hwalkSi, hExtWalk i hiArgs]
          have hiTargs : i < targs.length := by simpa [targs] using hiArgs
          rw [holEl_eq_getElem i targs hiTargs]
          simp only [targs, List.getElem_map]
          have hfreeArg : checkFreevars (numTvs localEnv) []
              (args.get ⟨i, hiArgs⟩) = true :=
            hcheckArgs _ (List.getElem_mem hiArgs)
          exact (checkFreevarsEmptyConvertUnconvertId _ (numTvs localEnv)
            hfreeArg).symm
      have hlookRun : lookupStEx loc (ofString "constructor") name ienv.infC st =
          (.success (params, types, id), st) :=
        (lookupStExSuccess loc (ofString "constructor") name ienv.infC st
          (params, types, id) st).mpr ⟨hlookI, rfl⟩
      have hfreshRun : freshUvars (ε := Option Locs × MlString) params.length st1 =
          (.success fresh, st2) :=
        (nFreshUvarSuccess (ε := Option Locs × MlString) params.length st1
          fresh st2).mpr ⟨hfreshParams, rfl⟩
      have hguardRun : Flapjack.Compiler.Inference.Infer.Operations.guard
          (decide (tsIH.length = types.length)) loc
          (MlString.concat [ofString "Constructor ",
            Flapjack.Compiler.Inference.InferTDisplay.idToString name,
            ofString " given ",
            .implode (Flapjack.holNumToDecString tsIH.length),
            ofString " arguments, but expected ",
            .implode (Flapjack.holNumToDecString types.length)]) st2 =
          (.success (), st2) :=
        (guardSuccess (decide (tsIH.length = types.length)) loc _ st2 () st2).mpr
          ⟨decide_eq_true_eq.mpr hLenTypes.symm, rfl, rfl⟩
      have haddRun : addConstraintsModel loc tsIH expected st2 =
          (.success (), stFinal) :=
        (addConstraintsSuccess loc tsIH expected st2 stFinal ()).mpr
          ⟨hLen, rfl, rfl, rfl, hActMid⟩
      have hrunCon : inferExpModel loc ienv (.con (some name) es) st =
          (.success (InferT.app fresh id), stFinal) := by
        simp only [inferExpModel]
        rw [bindSuccess]
        refine ⟨(params, types, id), st, hlookRun, ?_⟩
        rw [bindSuccess]
        refine ⟨tsIH, st1, hrunEs, ?_⟩
        rw [bindSuccess]
        refine ⟨fresh, st2, hfreshRun, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), st2, hguardRun, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stFinal, haddRun, ?_⟩
        exact (retSuccess (InferT.app fresh id) stFinal
          (InferT.app fresh id) stFinal).mpr ⟨rfl, rfl⟩
      have hsubFinal : subCompletion (numTvs localEnv) stFinal.nextUvar
          stFinal.subst (cs1 ++ constraintsExt) si := by
        refine ⟨hRest, ?_, ?_⟩
        · intro k hk
          have hkSi : k ∈ si.domain := by
            rw [hdomSi]
            exact hk
          simpa [HolFiniteMapExact.domain] using hkSi
        · intro uv huv
          exact hBi.1 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hdomStFinal : stFinal.subst.domain ⊆ {k : Nat | k < stFinal.nextUvar} := by
        intro k hk
        have hkSi := HolFiniteMapExact.submapFdomSubset mid si hMidSub hk
        rw [hdomSi] at hkSi
        exact hkSi
      have hconvFinal : SemanticT.app args id =
          convertT (tWalkstar si (InferT.app fresh id)) := by
        rw [convertT_walkstar_app_local si hwSi fresh id, hfreeArgsEq]
      refine ⟨InferT.app fresh id, stFinal, si, cs1 ++ constraintsExt,
        hrunCon, hsubFinal, hdomStFinal, hdomSi, hcompatFinal, hconvFinal⟩
    case refine_24 =>
      intro localEnv name arg body funs bindings t1 t2 free typed tail unique
        ihBody ihTail loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      have hfreeBoth : checkFreevars (numTvs localEnv) [] t1 = true ∧
          checkFreevars (numTvs localEnv) [] t2 = true := by
        simpa [checkFreevars, checkFreevarsList] using free
      have hfreeT1 : checkFreevars (numTvs localEnv) [] t1 = true :=
        hfreeBoth.1
      have hfreeT2 : checkFreevars (numTvs localEnv) [] t2 = true :=
        hfreeBoth.2
      have hwS : tWfs s :=
        subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
          constraints s ⟨hwSt, hsub⟩
      have hgroundS : ∀ uv : Nat, uv ∈ s.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s (.uvar uv)) := by
        intro uv huv
        exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hExt := extendOneProps st s constraints (numTvs localEnv) t1
        ⟨hwSt, hwS, hsub.1, hgroundS, hfreeT1, hdomS⟩
      dsimp only at hExt
      rcases hExt with ⟨hwS1, _hpureNew, hsubSS1, _hsubStS1, hcombined,
        hdomS1, hwalkS1, hgroundS1⟩
      let u : InferT := .uvar st.nextUvar
      let st1 : InferState := { st with nextUvar := st.nextUvar + 1 }
      let s1 : HolFiniteMapExact Nat InferT :=
        s.updateListEq [(st.nextUvar, unconvertT t1)]
      let cs1 : List (InferT × InferT) :=
        constraints ++ [(u, unconvertT t1)]
      let tenvEBind : TenvValExp := .bindName arg 0 t1 localEnv
      let ienv' : Env := { ienv with infV := nsBind arg (0, u) ienv.infV }
      have hrunFresh : freshUvar (ε := Option Locs × MlString) st =
          (.success u, st1) :=
        (freshUvarSuccess st u st1).mpr ⟨rfl, rfl⟩
      have hbase := ienvOkMore st.nextUvar st1.nextUvar ienv
        ⟨hienv, by
          change st.nextUvar ≤ st.nextUvar + 1
          omega⟩
      have huCheck : checkT 0 (fun k => k < st1.nextUvar) u := by
        rw [show u = InferT.uvar st.nextUvar from rfl, checkT_uvar]
        change st.nextUvar < st.nextUvar + 1
        omega
      have hVal1 := ienvValOk_nsBind (fun k => k < st1.nextUvar)
        ienv.infV arg u ⟨hbase.1, huCheck⟩
      have hienv1 : ienvOk (fun k => k < st1.nextUvar) ienv' :=
        ⟨hVal1, hbase.2.1, hbase.2.2⟩
      have hwSt1 : tWfs st1.subst := hwSt
      have hdomSt1 : st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa using hdomSt hk
        change k < st.nextUvar + 1
        omega
      have hsub1 : subCompletion (numTvs tenvEBind) st1.nextUvar
          st1.subst cs1 s1 := by
        have hnum : numTvs tenvEBind = numTvs localEnv := rfl
        rw [hnum]
        refine ⟨?_, ?_, ?_⟩
        · simpa only [cs1, s1, st1, u] using hcombined
        · intro k hk
          have hlt : k < st.nextUvar + 1 := by simpa [st1] using hk
          have hmem : k ∈ s1.domain := by
            have hdom : s1.domain = {k : Nat | k < st.nextUvar + 1} := by
              simpa only [s1] using hdomS1
            rw [hdom]
            exact hlt
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hgroundS1 uv (by simpa [HolFiniteMapExact.domain, s1] using huv)
      have hdomS1' : s1.domain = {k : Nat | k < st1.nextUvar} := by
        change s1.domain = {k : Nat | k < st.nextUvar + 1}
        simpa only [s1] using hdomS1
      have hcompatS1 : tCompat s s1 :=
        submapTCompat s1 s ⟨hwS1, hsubSS1⟩
      have hdomSS1 : s.domain ⊆ s1.domain := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa [hdomS] using hk
        rw [hdomS1']
        change k < st.nextUvar + 1
        omega
      have hwalkU : unconvertT t1 = tWalkstar s1 u := by
        simpa only [s1, u] using hwalkS1.symm
      have hrel1 := envRelCompleteBindOne s1 s (numTvs localEnv) ienv tenv
        localEnv arg t1 u hrel hcompatS1 hdomSS1 hfreeT1 hwalkU
      have hrel1' : envRelCompleteModel s1 ienv' tenv tenvEBind := by
        simpa only [ienv', tenvEBind] using hrel1
      obtain ⟨tBody, st2, s2, cs2, hrunBody, hsub2, hdomSt2, hdomS2,
        hcompat2, hEqBody⟩ :=
        ihBody loc s1 ienv' st1 cs1 ⟨hienv1, hwSt1, hdomSt1, hsub1, hdomS1', hrel1'⟩
      have hnumBind : numTvs tenvEBind = numTvs localEnv := rfl
      have hsub2' : subCompletion (numTvs localEnv) st2.nextUvar
          st2.subst cs2 s2 := by
        simpa only [tenvEBind, hnumBind] using hsub2
      have hwSt2 : tWfs st2.subst :=
        inferExpWfs.1 loc ienv' body st1 st2 tBody ⟨hrunBody, hwSt1⟩
      have hleFresh : st.nextUvar ≤ st1.nextUvar := by
        change st.nextUvar ≤ st.nextUvar + 1
        omega
      have hleBody :=
        inferExpNextUvarMono.1 loc ienv' body st1 st2 tBody hrunBody
      have hle2 : st.nextUvar ≤ st2.nextUvar := le_trans hleFresh hleBody
      have hienv2 := ienvOkMore st.nextUvar st2.nextUvar ienv ⟨hienv, hle2⟩
      have hcompatS2 : tCompat s s2 :=
        tCompatTrans s s1 s2 ⟨hcompatS1, hcompat2⟩
      have hdomIncl2 : s.domain ⊆ s2.domain := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa [hdomS] using hk
        rw [hdomS2]
        simp only [Set.mem_ofPred_eq] at hk' ⊢
        omega
      have hrel2 := envRelCompleteTCompat s s2 ienv tenv localEnv
        ⟨hcompatS2, hdomIncl2, hcompat2.2.1, hrel⟩
      obtain ⟨tsTail, stTail, sTail, csTail, hrunTail, hsubTail, hdomStTail,
        hdomSTail, hcompatTail, hEqTail⟩ :=
        ihTail loc s2 ienv st2 cs2
          ⟨hienv2, hwSt2, hdomSt2, hsub2', hdomS2, hrel2⟩
      have hrunFuns : inferFunsModel loc ienv ((name, arg, body) :: funs) st =
          (.success (InferT.app [u, tBody] 4 :: tsTail), stTail) := by
        simp only [inferFunsModel]
        rw [bindSuccess]
        refine ⟨u, st1, hrunFresh, ?_⟩
        rw [bindSuccess]
        refine ⟨tBody, st2, hrunBody, ?_⟩
        rw [bindSuccess]
        refine ⟨tsTail, stTail, hrunTail, ?_⟩
        exact (retSuccess (InferT.app [u, tBody] 4 :: tsTail) stTail
          (InferT.app [u, tBody] 4 :: tsTail) stTail).mpr ⟨rfl, rfl⟩
      have hwSTail : tWfs sTail := hcompatTail.2.1
      have hwalkS2U : tWalkstar s2 u = unconvertT t1 := by
        have h1 : tWalkstar s2 u = tWalkstar s2 (tWalkstar s1 u) :=
          (hcompat2.2.2 u).symm
        rw [h1, ← hwalkU]
        exact tWalkstarNoVars (numTvs localEnv) (unconvertT t1) s2
          ⟨hcompat2.2.1, checkFreevarsToCheckT (numTvs localEnv) t1 () hfreeT1⟩
      have hwalkTailU : tWalkstar sTail u = unconvertT t1 := by
        have h1 : tWalkstar sTail u = tWalkstar sTail (tWalkstar s2 u) :=
          (hcompatTail.2.2 u).symm
        rw [h1, hwalkS2U]
        exact tWalkstarNoVars (numTvs localEnv) (unconvertT t1) sTail
          ⟨hcompatTail.2.1, checkFreevarsToCheckT (numTvs localEnv) t1 () hfreeT1⟩
      have hcheckBodyWalk := checkT_tWalkstar_exp_local loc ienv' body st1 st2
        tBody (numTvs localEnv) cs2 s2 hrunBody hienv1.1 hwSt1 hsub2 hdomS2
      have hconvBodyS2 : tWalkstar s2 tBody = unconvertT t2 := by
        have h := congrArg unconvertT hEqBody
        rw [checkTEmptyUnconvertConvertId (tWalkstar s2 tBody)
          (numTvs localEnv) hcheckBodyWalk] at h
        exact h.symm
      have hwalkTailBody : tWalkstar sTail tBody = unconvertT t2 := by
        have h1 : tWalkstar sTail tBody =
            tWalkstar sTail (tWalkstar s2 tBody) :=
          (hcompatTail.2.2 tBody).symm
        rw [h1, hconvBodyS2]
        exact tWalkstarNoVars (numTvs localEnv) (unconvertT t2) sTail
          ⟨hcompatTail.2.1, checkFreevarsToCheckT (numTvs localEnv) t2 () hfreeT2⟩
      have hconvU : convertT (tWalkstar sTail u) = t1 := by
        rw [hwalkTailU]
        exact checkFreevarsEmptyConvertUnconvertId t1 (numTvs localEnv) hfreeT1
      have hconvB : convertT (tWalkstar sTail tBody) = t2 := by
        rw [hwalkTailBody]
        exact checkFreevarsEmptyConvertUnconvertId t2 (numTvs localEnv) hfreeT2
      have hconvHead : SemanticT.app [t1, t2] 4 =
          convertT (tWalkstar sTail (InferT.app [u, tBody] 4)) := by
        rw [convertT_walkstar_app_local sTail hwSTail [u, tBody] 4]
        simp only [List.map_cons, List.map_nil]
        rw [hconvU, hconvB]
      have hbindingsEq : ((name, SemanticT.app [t1, t2] 4) :: bindings).map
          Prod.snd = (InferT.app [u, tBody] 4 :: tsTail).map
            (fun x => convertT (tWalkstar sTail x)) := by
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨hconvHead, hEqTail⟩
      have hcompatFinal : tCompat s sTail :=
        tCompatTrans s s2 sTail
          ⟨hcompatS2, hcompatTail⟩
      refine ⟨InferT.app [u, tBody] 4 :: tsTail, stTail, sTail, csTail,
        hrunFuns, hsubTail, hdomStTail, hdomSTail, hcompatFinal, hbindingsEq⟩
    case refine_18 =>
      intro localEnv funs e t bindings functions body ihFunctions ihBody
        loc s ienv st constraints hpre
      rcases hpre with ⟨hienv, hwSt, hdomSt, hsub, hdomS, hrel⟩
      let localEnv' := bindVarList 0 bindings localEnv
      have hnumBind : numTvs localEnv' = numTvs localEnv :=
        Flapjack.TypeSysProps.numTvsBindVarList 0 bindings localEnv
      have hnumBindRaw : numTvs (bindVarList 0 bindings localEnv) =
          numTvs localEnv :=
        Flapjack.TypeSysProps.numTvsBindVarList 0 bindings localEnv
      have hmapFst := Flapjack.TypeSysProps.typeFunsMapFst funs tenv
        localEnv' bindings functions
      have hnodupFuns := Flapjack.TypeSysProps.typeFunsDistinct tenv
        localEnv' funs bindings functions
      have hlenFB : funs.length = bindings.length := by
        simpa using congrArg List.length hmapFst
      have hnodupBind : (bindings.map Prod.fst).Nodup := by
        rw [← hmapFst]
        exact hnodupFuns
      have hwS : tWfs s :=
        subCompletionWfs (numTvs localEnv) st.nextUvar st.subst
          constraints s ⟨hwSt, hsub⟩
      have hgroundS : ∀ uv : Nat, uv ∈ s.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar s (.uvar uv)) := by
        intro uv huv
        exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      let funTys : List SemanticT := bindings.map Prod.snd
      have hcheckFunTys : ∀ ty ∈ funTys,
          checkFreevars (numTvs localEnv) [] ty = true := by
        intro ty hty
        rcases List.mem_map.mp hty with ⟨entry, hentry, rfl⟩
        have hlookList : bindings.lookup entry.1 = some entry.2 := by
          exact Flapjack.Misc.listLookupOfMemNodup bindings entry.1 entry.2
            hentry hnodupBind
        obtain ⟨_, _, htyEq, hfree'⟩ :=
          Flapjack.TypeSysProps.typeFunsTfn tenv localEnv' funs bindings
            entry.2 entry.1 ⟨functions, hlookList⟩
        rw [← hnumBind, htyEq]
        exact hfree'
      have hExt := extendMultiProps st constraints s funTys (numTvs localEnv)
        ⟨hwSt, hwS, hsub.1, hgroundS, hcheckFunTys, hdomS⟩
      dsimp only at hExt
      rcases hExt with ⟨hExtPureS_, hExtPureSt_, hExtWfs_, hExtSubmapS_,
        hExtSubmapSt_, hExtDom_, hExtWalk_, hExtGround_⟩
      let tys : List Nat :=
        (List.range funTys.length).map (fun i => st.nextUvar + i)
      let targs : List InferT := funTys.map unconvertT
      let newConstraints : List (InferT × InferT) :=
        (tys.map InferT.uvar).zip targs
      let sExt : HolFiniteMapExact Nat InferT := s.updateListEq (tys.zip targs)
      let csExt : List (InferT × InferT) := constraints ++ newConstraints
      have hExtPureS : pureAddConstraints s newConstraints sExt := by
        simpa only [newConstraints, tys, targs, sExt] using hExtPureS_
      have hExtPureSt : pureAddConstraints st.subst csExt sExt := by
        simpa only [csExt, newConstraints, tys, targs, sExt] using hExtPureSt_
      have hExtWfs : tWfs sExt := by
        simpa only [sExt, tys, targs] using hExtWfs_
      have hExtSubmapS : s.submap sExt := by
        simpa only [sExt, tys, targs] using hExtSubmapS_
      have hExtSubmapSt : st.subst.submap sExt := by
        simpa only [sExt, tys, targs] using hExtSubmapSt_
      have hExtDom : sExt.domain =
          {k : Nat | k < st.nextUvar + funTys.length} := by
        simpa only [sExt, tys, targs] using hExtDom_
      have hExtWalk : ∀ n : Nat, n < funTys.length →
          tWalkstar sExt (.uvar (st.nextUvar + n)) = holEl n targs := by
        intro n hn
        simpa only [sExt, tys, targs] using hExtWalk_ n hn
      have hExtGround : ∀ uv : Nat, uv ∈ sExt.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sExt (.uvar uv)) := by
        intro uv huv
        simpa only [sExt, tys, targs] using hExtGround_ uv huv
      let uvars : List InferT :=
        (List.range funs.length).map (fun i => InferT.uvar (st.nextUvar + i))
      let st1 : InferState := { st with nextUvar := st.nextUvar + funs.length }
      have hlenFT : funs.length = funTys.length := by
        simp [funTys, hlenFB]
      have hfreshRun : freshUvars (ε := Option Locs × MlString) funs.length st =
          (.success uvars, st1) :=
        (nFreshUvarSuccess (ε := Option Locs × MlString) funs.length st
          uvars st1).mpr ⟨rfl, rfl⟩
      have hdomSExtState : sExt.domain = {k : Nat | k < st1.nextUvar} := by
        change sExt.domain = {k : Nat | k < st.nextUvar + funs.length}
        rw [hlenFT]
        exact hExtDom
      have hdomSt1 : st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa using hdomSt hk
        change k < st.nextUvar + funs.length
        omega
      have hsubExtState : subCompletion (numTvs localEnv) st1.nextUvar
          st.subst csExt sExt := by
        refine ⟨hExtPureSt, ?_, ?_⟩
        · intro k hk
          have hmem : k ∈ sExt.domain := by
            rw [hdomSExtState]
            exact hk
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hExtGround uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hcompatSExt : tCompat s sExt :=
        submapTCompat sExt s ⟨hExtWfs, hExtSubmapS⟩
      have hdomInclSExt : s.domain ⊆ sExt.domain := by
        intro k hk
        have hk' : k < st.nextUvar := by simpa [hdomS] using hk
        rw [hdomSExtState]
        change k < st.nextUvar + funs.length
        omega
      have hrelBase := envRelCompleteTCompat s sExt ienv tenv localEnv
        ⟨hcompatSExt, hdomInclSExt, hExtWfs, hrel⟩
      let mappedNew : List (MlString × (Nat × InferT)) :=
        List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar)))
          funs uvars
      let newBindings : List (MlString × InferT) :=
        (bindings.zip uvars).map (fun p => (p.1.1, p.2))
      let envFull : Env :=
        { ienv with infV := nsAppend (alistToNs mappedNew) ienv.infV }
      have hlenUV : uvars.length = bindings.length := by
        simp [uvars, hlenFB]
      have hmappedNewEq : mappedNew =
          newBindings.map (fun entry => (entry.1, ((0 : Nat), entry.2))) := by
        simp only [mappedNew, newBindings, List.map_map]
        rw [zipWith_fst_congr_map_zip
          (g := fun name uvar => (name, ((0 : Nat), uvar))) hmapFst]
        rfl
      have hnewBindKeys : newBindings.map Prod.fst = bindings.map Prod.fst := by
        have hzipfst : (bindings.zip uvars).map Prod.fst = bindings :=
          List.map_fst_zip (Nat.le_of_eq hlenUV.symm)
        calc
          newBindings.map Prod.fst
              = (bindings.zip uvars).map (fun p : (MlString × SemanticT) × InferT =>
                  p.1.1) := by
                simp only [newBindings, List.map_map, Function.comp_def]
          _ = ((bindings.zip uvars).map Prod.fst).map Prod.fst := by
                simp only [List.map_map, Function.comp_def]
          _ = bindings.map Prod.fst := by rw [hzipfst]
      have hnodupNew : (newBindings.map Prod.fst).Nodup := by
        rw [hnewBindKeys]
        exact hnodupBind
      have hrelExt : envRelCompleteModel sExt envFull tenv localEnv' := by
        refine ⟨?_, ?_, ?_⟩
        · simpa only [envFull] using hrelBase.1
        · simpa only [envFull] using hrelBase.2.1
        · intro x tvs t hlookVar
          cases x with
          | long mn rest =>
            simp only [localEnv', lookupVarBindVarList] at hlookVar
            obtain ⟨hclosed, tvs2, t2, hns, happrox⟩ :=
              hrelBase.2.2 (.long mn rest) tvs t hlookVar
            refine ⟨hclosed, tvs2, t2, ?_, by simpa only [hnumBind] using happrox⟩
            have hlookEnvFull : nsLookup envFull.infV (.long mn rest) =
                nsLookup ienv.infV (.long mn rest) := by
              rcases ienv with ⟨v, c, tt⟩
              cases v with
              | bind vals mods =>
                simp [envFull, nsAppend, alistToNs, nsLookup]
            rw [hlookEnvFull]
            exact hns
          | short id =>
            simp only [localEnv', lookupVarBindVarList] at hlookVar
            cases hbindLook : holALookup bindings id with
            | none =>
              simp only [hbindLook] at hlookVar
              obtain ⟨hclosed, tvs2, t2, hns, happrox⟩ :=
                hrelBase.2.2 (.short id) tvs t hlookVar
              refine ⟨hclosed, tvs2, t2, ?_, by simpa only [hnumBind] using happrox⟩
              have hlookNewNone : newBindings.lookup id = none := by
                cases h : newBindings.lookup id with
                | none => rfl
                | some v =>
                  have hmem : (id, v) ∈ newBindings :=
                    Flapjack.Misc.lookupMem newBindings id v h
                  have hidMem : id ∈ bindings.map Prod.fst := by
                    rw [← hnewBindKeys]
                    exact List.mem_map.mpr ⟨(id, v), hmem, rfl⟩
                  obtain ⟨entry, hentry, hkey⟩ := List.mem_map.mp hidMem
                  rcases entry with ⟨key, val⟩
                  change key = id at hkey
                  rw [hkey] at hentry
                  have hentryId : (id, val) ∈ bindings := hentry
                  have hsome := Flapjack.holALookup_of_distinct_member bindings
                    id val ⟨hnodupBind, hentryId⟩
                  rw [hbindLook] at hsome
                  simp at hsome
              have hlookMappedNone : mappedNew.lookup id = none := by
                rw [hmappedNewEq, lookup_mapBind_local]
                simp [hlookNewNone]
              have hlookEnvFull : nsLookup envFull.infV (.short id) =
                  nsLookup ienv.infV (.short id) := by
                rcases ienv with ⟨v, c, tt⟩
                cases v with
                | bind vals mods =>
                  simp only [envFull, nsAppend, alistToNs, nsLookup,
                    List.nil_append, List.lookup_append, hlookMappedNone]
                  rfl
              rw [hlookEnvFull]
              exact hns
            | some ty =>
              simp only [hbindLook, Option.some.injEq, Prod.mk.injEq] at hlookVar
              obtain ⟨htvs, ht⟩ := hlookVar
              subst tvs
              subst t
              have hmemB : (id, ty) ∈ bindings :=
                Flapjack.holALookup_member bindings id ty hbindLook
              obtain ⟨i, hi, hgetB⟩ := List.mem_iff_getElem.mp hmemB
              have hiFun : i < funs.length := by
                have hl := congrArg List.length hmapFst
                simp only [List.length_map] at hl
                omega
              have hfunsGet : (funs[i]'hiFun).1 = id := by
                have hmapGet? := congrArg (fun l : List MlString => l[i]?) hmapFst
                rw [List.getElem?_map, List.getElem?_map,
                  List.getElem?_eq_getElem hiFun,
                  List.getElem?_eq_getElem hi] at hmapGet?
                simp only [Option.map_some, Option.some.injEq] at hmapGet?
                rw [hmapGet?]
                simp [hgetB]
              have hiU : i < uvars.length := by simp [uvars, hiFun]
              have huvarsGet : uvars[i]'hiU = InferT.uvar (st.nextUvar + i) := by
                simp [uvars, List.getElem_map, List.getElem_range]
              have hiArgs : i < funTys.length := by simp [funTys, hi]
              have hiTargs : i < targs.length := by simp [targs, hiArgs]
              have hholGet : holEl i targs = unconvertT ty := by
                rw [holEl_eq_getElem i targs hiTargs]
                simp only [targs, funTys, List.getElem_map, List.getElem_map]
                simp [hgetB]
              have hwalkUV : tWalkstar sExt (uvars[i]'hiU) = unconvertT ty := by
                rw [huvarsGet, hExtWalk i hiArgs, hholGet]
              have hlookBindList : bindings.lookup id = some ty := by
                rw [← holALookup_eq_lookup]
                exact hbindLook
              obtain ⟨_, _, htyEq, hfreeTy'⟩ :=
                Flapjack.TypeSysProps.typeFunsTfn tenv localEnv' funs bindings
                  ty id ⟨functions, hlookBindList⟩
              have hfreeTy : checkFreevars (numTvs localEnv) [] ty = true := by
                rw [← hnumBind, htyEq]
                exact hfreeTy'
              have hlenNB : newBindings.length = bindings.length := by
                simp [newBindings, List.length_zip, hlenUV]
              have hiNB : i < newBindings.length := by
                rw [hlenNB]
                exact hi
              have hgetNB : newBindings[i]'hiNB = (id, uvars[i]'hiU) := by
                simp [newBindings, List.getElem_map, List.getElem_zip, hgetB]
              have hmemNB : (id, uvars[i]'hiU) ∈ newBindings :=
                List.mem_iff_getElem.mpr ⟨i, hiNB, hgetNB⟩
              have hALnew : holALookup newBindings id = some (uvars[i]'hiU) :=
                Flapjack.holALookup_of_distinct_member newBindings id
                  (uvars[i]'hiU) ⟨hnodupNew, hmemNB⟩
              have hlookNB : newBindings.lookup id = some (uvars[i]'hiU) := by
                rw [← holALookup_eq_lookup]
                exact hALnew
              have hlookMapped : mappedNew.lookup id =
                  some ((0 : Nat), uvars[i]'hiU) := by
                rw [hmappedNewEq, lookup_mapBind_local]
                simp [hlookNB]
              have hfirst : nsLookup (alistToNs mappedNew :
                  Namespace MlString MlString (Nat × InferT)) (.short id) =
                  some ((0 : Nat), uvars[i]'hiU) :=
                (nsLookup_alistToNs_some (M := MlString) (N := MlString)
                  (V := Nat × InferT) mappedNew (.short id)
                  ((0 : Nat), uvars[i]'hiU)).mpr ⟨id, rfl, hlookMapped⟩
              have hnsNew : nsLookup envFull.infV (.short id) =
                  some ((0 : Nat), uvars[i]'hiU) :=
                (nsLookup_nsAppend_some (M := MlString) (N := MlString)
                  (V := Nat × InferT) (alistToNs mappedNew) (.short id)
                  ienv.infV ((0 : Nat), uvars[i]'hiU)).mpr (Or.inl hfirst)
              refine ⟨⟨numTvs localEnv, hfreeTy⟩, 0, uvars[i]'hiU, hnsNew, ?_⟩
              simpa only [hnumBind] using
                tschemeApproxZeroOfWalk (numTvs localEnv) sExt ty
                  (uvars[i]'hiU) hExtWfs hfreeTy hwalkUV
      have huvarsChecked : ∀ y ∈ uvars,
          checkT 0 (fun k => k < st1.nextUvar) y := by
        intro y hy
        simp only [uvars, List.mem_map, List.mem_range] at hy
        rcases hy with ⟨i, hi, rfl⟩
        rw [checkT_uvar]
        change st.nextUvar + i < st.nextUvar + funs.length
        omega
      have hleSt1 : st.nextUvar ≤ st1.nextUvar := by
        change st.nextUvar ≤ st.nextUvar + funs.length
        omega
      have hienvAtSt1 := ienvOkMore st.nextUvar st1.nextUvar ienv
        ⟨hienv, hleSt1⟩
      have hValFull := ienvValOk_appendZipWith
        (fun k => k < st1.nextUvar) funs uvars ienv.infV
        ⟨hienvAtSt1.1, huvarsChecked⟩
      have hienvEnvFull : ienvOk (fun k => k < st1.nextUvar) envFull := by
        refine ⟨?_, hienvAtSt1.2.1, hienvAtSt1.2.2⟩
        simpa only [envFull, mappedNew] using hValFull
      have hsubExtState' : subCompletion (numTvs localEnv') st1.nextUvar
          st.subst csExt sExt := by
        rw [hnumBind]
        exact hsubExtState
      obtain ⟨funsTs, stF, sF, csF, hrunFuns, hsubF, hdomStF, hdomSF,
        hcompatF, hEqFunsBindings⟩ :=
        ihFunctions loc sExt envFull st1 csExt
          ⟨hienvEnvFull, hwSt, hdomSt1, hsubExtState', hdomSExtState, hrelExt⟩
      have hwStF : tWfs stF.subst :=
        inferExpWfs.2.2.2 loc envFull funs st1 stF funsTs ⟨hrunFuns, hwSt⟩
      have hwSF : tWfs sF := hcompatF.2.1
      have hlenFunsTs : funs.length = funsTs.length :=
        inferFunsLength loc envFull funs funsTs st1 stF hrunFuns
      have hcheckFuns0 : ∀ ty ∈ funsTs,
          checkT 0 (fun k => k < stF.nextUvar) ty :=
        inferExpCheckT.2.2.2 loc envFull funs st1 stF funsTs
          ⟨hrunFuns, hienvEnvFull.1⟩
      have hgroundSF : ∀ uv : Nat, uv ∈ sF.domain →
          checkT (numTvs localEnv) (fun _ => False)
            (tWalkstar sF (.uvar uv)) := by
        intro uv huv
        have h := hsubF.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
        simpa only [hnumBindRaw] using h
      have hcheckNormF : ∀ ty ∈ funsTs,
          checkT (numTvs localEnv) (fun _ => False) (tWalkstar sF ty) := by
        intro ty hty
        have h0 := hcheckFuns0 ty hty
        have hless := (checkTLess sF (numTvs localEnv)
          (fun k => k < stF.nextUvar)).1 ty ⟨hwSF, hgroundSF, h0⟩
        have hpred : (fun v : Nat => v < stF.nextUvar ∧ v ∉ sF.domain) =
            fun _ => False := by
          funext v
          have hv : v ∈ sF.domain ↔ v < stF.nextUvar := by
            rw [hdomSF]
            simp
          simp [hv]
        rwa [hpred] at hless
      have hwalkAdd : ∀ p ∈ uvars.zip funsTs,
          tWalkstar sF p.1 = tWalkstar sF p.2 := by
        apply forall_mem_zip_local
        intro i hiU hiF
        have hiFun : i < funs.length := by
          simpa [uvars] using hiU
        have hiBind : i < bindings.length := by
          omega
        have hiArgs : i < funTys.length := by simp [funTys, hiBind]
        have hiTargs : i < targs.length := by simp [targs, hiArgs]
        have huvarGet : uvars[i]'hiU = InferT.uvar (st.nextUvar + i) := by
          simp [uvars, List.getElem_map, List.getElem_range]
        have hwalkExt : tWalkstar sExt (uvars[i]'hiU) =
            unconvertT (bindings[i]'hiBind).2 := by
          rw [huvarGet, hExtWalk i hiArgs, holEl_eq_getElem i targs hiTargs]
          simp [targs, funTys, List.getElem_map]
        have hbindTyEq : convertT (tWalkstar sF (funsTs[i]'hiF)) =
            (bindings[i]'hiBind).2 := by
          have hget? := congrArg (fun l : List SemanticT => l[i]?) hEqFunsBindings
          rw [List.getElem?_map, List.getElem?_map,
            List.getElem?_eq_getElem hiBind,
            List.getElem?_eq_getElem hiF] at hget?
          simp only [Option.map_some, Option.some.injEq] at hget?
          exact hget?.symm
        have hunconvBind : unconvertT ((bindings[i]'hiBind).2) =
            tWalkstar sF (funsTs[i]'hiF) := by
          rw [← hbindTyEq]
          exact checkTEmptyUnconvertConvertId _ (numTvs localEnv)
            (hcheckNormF (funsTs[i]'hiF) (by simp))
        calc
          tWalkstar sF (uvars[i]'hiU)
              = tWalkstar sF (tWalkstar sExt (uvars[i]'hiU)) :=
                (hcompatF.2.2 (uvars[i]'hiU)).symm
          _ = tWalkstar sF (unconvertT (bindings[i]'hiBind).2) := by
                rw [hwalkExt]
          _ = tWalkstar sF (tWalkstar sF (funsTs[i]'hiF)) := by
                rw [hunconvBind]
          _ = tWalkstar sF (funsTs[i]'hiF) :=
                tWalkstarIdempotent sF hwSF _
      have hIgnoreAdd : pureAddConstraints sF (uvars.zip funsTs) sF :=
        pureAddConstraintsIgnore sF (uvars.zip funsTs) ⟨hwSF, hwalkAdd⟩
      have hCombined : pureAddConstraints stF.subst
          (csF ++ (uvars.zip funsTs)) sF :=
        (pureAddConstraintsAppend stF.subst csF sF (uvars.zip funsTs)).mpr
          ⟨sF, hsubF.1, hIgnoreAdd⟩
      obtain ⟨si, hSwapped, hCompatSiSF, hCompatSFSi⟩ :=
        pureAddConstraintsSwap stF.subst csF (uvars.zip funsTs) sF
          ⟨hwStF, hCombined⟩
      rcases (pureAddConstraintsAppend stF.subst (uvars.zip funsTs) si
          csF).mp hSwapped with ⟨mid, hAddMid, hRest⟩
      let stAdd : InferState := { stF with subst := mid }
      have hlenUVFT : uvars.length = funsTs.length := by
        simp [uvars, hlenFunsTs]
      have haddRun : addConstraintsModel loc uvars funsTs stF =
          (.success (), stAdd) :=
        (addConstraintsSuccess loc uvars funsTs stF stAdd ()).mpr
          ⟨hlenUVFT, rfl, rfl, rfl, hAddMid⟩
      have hwMid : tWfs mid :=
        pureAddConstraintsWfs stF.subst (uvars.zip funsTs) mid ⟨hAddMid, hwStF⟩
      have hBi := tCompatBiGround sF (numTvs localEnv) si
        ⟨hgroundSF, hCompatSFSi, hCompatSiSF⟩
      have hdomSi : si.domain = {k : Nat | k < stAdd.nextUvar} := by
        change si.domain = {k : Nat | k < stF.nextUvar}
        rw [← hBi.2.1, hdomSF]
      have hMidSub : mid.submap si :=
        (pureAddConstraintsSuccess mid csF si ⟨hwMid, hRest⟩).1
      have hdomStAdd : stAdd.subst.domain ⊆
          {k : Nat | k < stAdd.nextUvar} := by
        intro k hk
        have hkSi := HolFiniteMapExact.submapFdomSubset mid si hMidSub hk
        rw [hdomSi] at hkSi
        exact hkSi
      have hsubAdd : subCompletion (numTvs localEnv) stAdd.nextUvar
          stAdd.subst csF si := by
        refine ⟨hRest, ?_, ?_⟩
        · intro k hk
          have hmem : k ∈ si.domain := by
            rw [hdomSi]
            exact hk
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hBi.1 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hsubAdd' : subCompletion (numTvs localEnv') stAdd.nextUvar
          stAdd.subst csF si := by
        rw [hnumBind]
        exact hsubAdd
      have hcompatExtSi : tCompat sExt si :=
        tCompatTrans sExt sF si ⟨hcompatF, hCompatSFSi⟩
      have hleFuns :=
        inferExpNextUvarMono.2.2.2 loc envFull funs st1 stF funsTs hrunFuns
      have hdomInclExtSi : sExt.domain ⊆ si.domain := by
        intro k hk
        rw [hdomSExtState] at hk
        rw [hdomSi]
        change k < stF.nextUvar
        simp only [Set.mem_ofPred_eq] at hk
        omega
      have hrelBody := envRelCompleteTCompat sExt si envFull tenv localEnv'
        ⟨hcompatExtSi, hdomInclExtSi, hCompatSFSi.2.1, hrelExt⟩
      have hienvAdd := ienvOkMore st1.nextUvar stF.nextUvar envFull
        ⟨hienvEnvFull, hleFuns⟩
      obtain ⟨tBody, stBody, sBody, csBody, hrunBody, hsubBody, hdomStBody,
        hdomSBody, hcompatBody, hEqBody⟩ :=
        ihBody loc si envFull stAdd csF
          ⟨hienvAdd, hwMid, hdomStAdd, hsubAdd', hdomSi, hrelBody⟩
      have hsubBody' : subCompletion (numTvs localEnv) stBody.nextUvar
          stBody.subst csBody sBody := by
        rw [← hnumBind]
        exact hsubBody
      have hdupRun : checkDups loc
          (fun n => MlString.concat [ofString "Duplicate function name ", n,
            ofString " in mutually recursive function definition"])
          (funs.map Prod.fst) st = (.success (), st) :=
        (checkDups_success loc _
          (funs.map Prod.fst) st () st).mpr ⟨rfl, hnodupFuns⟩
      have hretEnv : ret (state := InferState)
          (exception := Option Locs × MlString) (nsAppend (alistToNs mappedNew)
            ienv.infV) st1 = (.success (nsAppend (alistToNs mappedNew)
              ienv.infV), st1) :=
        (retSuccess _ st1 _ st1).mpr ⟨rfl, rfl⟩
      have hrunLetrec : inferExpModel loc ienv (.letrec funs e) st =
          (.success tBody, stBody) := by
        simp only [inferExpModel]
        rw [ignoreBindSuccess]
        refine ⟨(), st, hdupRun, ?_⟩
        rw [bindSuccess]
        refine ⟨uvars, st1, hfreshRun, ?_⟩
        rw [bindSuccess]
        refine ⟨nsAppend (alistToNs mappedNew) ienv.infV, st1, hretEnv, ?_⟩
        rw [bindSuccess]
        refine ⟨funsTs, stF, hrunFuns, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stAdd, haddRun, ?_⟩
        rw [bindSuccess]
        refine ⟨tBody, stBody, hrunBody, ?_⟩
        exact (retSuccess tBody stBody tBody stBody).mpr ⟨rfl, rfl⟩
      have hcompatAdd : tCompat s si :=
        tCompatTrans s sExt si ⟨hcompatSExt, hcompatExtSi⟩
      have hcompatFinal : tCompat s sBody :=
        tCompatTrans s si sBody ⟨hcompatAdd, hcompatBody⟩
      refine ⟨tBody, stBody, sBody, csBody, hrunLetrec, hsubBody',
        hdomStBody, hdomSBody, hcompatFinal, hEqBody⟩
    case refine_25 =>
      intro localEnv input output x hx
      simp at hx
    case refine_26 =>
      intro localEnv input output p body rest bindings distinct pattern
        expression tail ihBody ihTail x hx
      rcases x with ⟨px, bx⟩
      simp only [List.mem_cons, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | htail
      · refine ⟨bindings, distinct, pattern, expression, ?_⟩
        intro loc s ienv st constraints hpre
        have hbody := ihBody loc s ienv st constraints hpre
        simpa [Flapjack.TypeSysProps.numTvsBindVarList] using hbody
      · exact ihTail (px, bx) htail

end Flapjack.Compiler.Inference.InferEComplete
