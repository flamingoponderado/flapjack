module

public import Flapjack.Compiler.Inference.InferEComplete.PatternComplete
public import Flapjack.Compiler.Inference.InferEComplete.CompletionHelpers
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferEComplete.WalkstarFacts
public import Flapjack.Compiler.Inference.InferEComplete.ConstraintLemmas
public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.EnvMonotone
public import Flapjack.Compiler.Inference.Infer.Duplicates
public import Flapjack.Compiler.Inference.EnvRel.Soundness
public import Flapjack.TypeSysProps.Environment
public import Flapjack.NamespaceProps.AlistLookup
public import Flapjack.NamespaceProps.AppendLookup
public import Flapjack.FiniteMap.AlistExact.LookupAgreement

@[expose] public section

/-! Pattern-match-case completeness: `infer_pes_complete` from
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
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

namespace PesCompleteWitness

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential witness for the inner result map (HOL `s'''`). -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferPesComplete_s2
    (s2 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup = s2.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Same-module existential witness for the final result map (HOL `s''`). -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferPesComplete_s3
    (s3 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).lookup = s3.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).finiteSupport =
        s3.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3) = s3 := by
  cases s3
  exact ⟨rfl, rfl, rfl⟩

end PesCompleteWitness

private theorem lookup_mapBind_local {α : Type} [BEq α] [LawfulBEq α]
    (entries : List (α × InferT)) (key : α) :
    (entries.map (fun entry => (entry.1, ((0 : Nat), entry.2)))).lookup key =
      (entries.lookup key).map (fun value => ((0 : Nat), value)) := by
  classical
  rw [← holALookup_eq_lookup]
  rw [holALookup_map_keyPreserving entries
    (fun entry => (entry.1, ((0 : Nat), entry.2))) key (by
      intro x _
      rfl)]
  rw [holALookup_eq_lookup]

private theorem checkT_tWalkstar_pattern_local
    (l : LocErrInfo) (ienv : Env) (p : Pat) (st : InferState)
    (t : InferT) (nb : PatternBindings) (st' : InferState) (tvs : Nat)
    (cs : List (InferT × InferT)) (s : HolFiniteMapExact Nat InferT)
    (hrun : inferPatternModel l ienv p st = (.success (t, nb), st'))
    (hwSt : tWfs st.subst)
    (hsub : subCompletion tvs st'.nextUvar st'.subst cs s)
    (hdomS : s.domain = {k : Nat | k < st'.nextUvar}) :
    checkT tvs (fun _ => False) (tWalkstar s t) := by
  have hwSt' := inferPatternWfs.1 l ienv p st t nb st' ⟨hwSt, hrun⟩
  have hwS := subCompletionWfs tvs st'.nextUvar st'.subst cs s ⟨hwSt', hsub⟩
  have hcheck0 := (inferPatternCheckT.1 l ienv p st t nb st' hrun).2
  have hground : ∀ uv : Nat, uv < st'.nextUvar →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    have hmem : uv ∈ s.domain := by
      change s.lookup uv ≠ none
      exact hsub.2.1 uv huv
    exact hsub.2.2 uv hmem
  exact subCompletionCompletes s st'.nextUvar t tvs
    ⟨hwS, hcheck0, hdomS, hground⟩

private theorem checkT_tWalkstar_exp_local
    (l : LocErrInfo) (ienv : Env) (e : AstHOL.Exp) (st st' : InferState)
    (t : InferT) (tvs : Nat) (cs : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (hrun : inferExpModel l ienv e st = (.success t, st'))
    (hienvVal : ienvValOk (fun k => k < st.nextUvar) ienv.infV)
    (hwSt : tWfs st.subst)
    (hsub : subCompletion tvs st'.nextUvar st'.subst cs s)
    (hdomS : s.domain = {k : Nat | k < st'.nextUvar}) :
    checkT tvs (fun _ => False) (tWalkstar s t) := by
  have hwSt' := inferExpWfs.1 l ienv e st st' t ⟨hrun, hwSt⟩
  have hwS := subCompletionWfs tvs st'.nextUvar st'.subst cs s ⟨hwSt', hsub⟩
  have hcheck0 := inferExpCheckT.1 l ienv e st st' t ⟨hrun, hienvVal⟩
  have hground : ∀ uv : Nat, uv < st'.nextUvar →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    have hmem : uv ∈ s.domain := by
      change s.lookup uv ≠ none
      exact hsub.2.1 uv huv
    exact hsub.2.2 uv hmem
  exact subCompletionCompletes s st'.nextUvar t tvs
    ⟨hwS, hcheck0, hdomS, hground⟩

private theorem addConstraintCompletion (l : LocErrInfo) (tvs : Nat)
    (st : InferState) (sx : HolFiniteMapExact Nat InferT)
    (cs : List (InferT × InferT)) (a b : InferT)
    (hwSt : tWfs st.subst)
    (hsub : subCompletion tvs st.nextUvar st.subst cs sx)
    (hdomSx : sx.domain = {k : Nat | k < st.nextUvar})
    (hwalk : tWalkstar sx a = tWalkstar sx b) :
    ∃ (stA : InferState) (si : HolFiniteMapExact Nat InferT),
      addConstraintModel l a b st = (.success (), stA) ∧
      stA.nextUvar = st.nextUvar ∧ stA.nextId = st.nextId ∧
      subCompletion tvs stA.nextUvar stA.subst cs si ∧
      si.domain = sx.domain ∧
      stA.subst.domain ⊆ {k : Nat | k < stA.nextUvar} ∧
      tCompat si sx ∧ tCompat sx si ∧ tWfs stA.subst ∧
      (∀ uv : Nat, uv ∈ si.domain →
        checkT tvs (fun _ => False) (tWalkstar si (.uvar uv))) := by
  rcases hsub with ⟨hpure, hcov, hcheck⟩
  have hwsx : tWfs sx := pureAddConstraintsWfs st.subst cs sx ⟨hpure, hwSt⟩
  have hgroundSx : ∀ uv : Nat, uv ∈ sx.domain →
      checkT tvs (fun _ => False) (tWalkstar sx (.uvar uv)) := by
    intro uv huv
    exact hcheck uv (by simpa [HolFiniteMapExact.domain] using huv)
  have hignore : pureAddConstraints sx [(a, b)] sx := by
    apply pureAddConstraintsIgnore sx [(a, b)]
    refine ⟨hwsx, ?_⟩
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact hwalk
  have hcombined : pureAddConstraints st.subst (cs ++ [(a, b)]) sx :=
    (pureAddConstraintsAppend st.subst cs sx [(a, b)]).mpr ⟨sx, hpure, hignore⟩
  obtain ⟨si, hsiPure, hCompatSiSx, hCompatSxSi⟩ :=
    pureAddConstraintsSwap st.subst cs [(a, b)] sx ⟨hwSt, hcombined⟩
  have hsiPure' : pureAddConstraints st.subst ((a, b) :: cs) si := by
    simpa using hsiPure
  simp only [pureAddConstraints] at hsiPure'
  rcases hsiPure' with ⟨mid, huni, hrest⟩
  let stA : InferState := { st with subst := mid }
  have hadd : addConstraintModel l a b st = (.success (), stA) := by
    apply (addConstraintSuccess2 l a b st stA ()).mpr
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp only [pureAddConstraints, stA]
    exact ⟨mid, huni, by simp⟩
  have hwMid : tWfs mid := tUnifyWfs st.subst a b mid ⟨hwSt, huni⟩
  have hBi := tCompatBiGround sx tvs si ⟨hgroundSx, hCompatSxSi, hCompatSiSx⟩
  have hgroundSi := hBi.1
  have hdomEq : sx.domain = si.domain := hBi.2.1
  have hsubSi : subCompletion tvs stA.nextUvar stA.subst cs si := by
    refine ⟨hrest, ?_, ?_⟩
    · intro k hk
      have hkSx : k ∈ sx.domain := by
        rw [hdomSx]
        simpa [stA] using hk
      have hkSi : k ∈ si.domain := by
        rw [← hdomEq]
        exact hkSx
      simpa [HolFiniteMapExact.domain] using hkSi
    · intro uv huv
      exact hgroundSi uv (by simpa [HolFiniteMapExact.domain] using huv)
  have hdomStA : stA.subst.domain ⊆ {k : Nat | k < stA.nextUvar} := by
    have hmidSub : mid.submap si :=
      (pureAddConstraintsSuccess mid cs si ⟨hwMid, hrest⟩).1
    intro k hk
    have hkSi : k ∈ si.domain := HolFiniteMapExact.submapFdomSubset mid si hmidSub hk
    have hkSx : k ∈ sx.domain := by
      rw [hdomEq]
      exact hkSi
    rw [hdomSx] at hkSx
    simpa [stA] using hkSx
  refine ⟨stA, si, hadd, rfl, rfl, hsubSi, ?_, hdomStA,
    hCompatSiSx, hCompatSxSi, hwMid, hgroundSi⟩
  rw [hdomEq]

private theorem envRelCompleteBindList
    (s base : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (ienv : Env) (tenv : TypeEnv) (tenvE : TenvValExp)
    (bindings : List (MlString × SemanticT))
    (newBindings : List (MlString × InferT))
    (hbase : envRelCompleteModel base ienv tenv tenvE)
    (hcompat : tCompat base s)
    (hdom : base.domain ⊆ s.domain)
    (hsimp : simpTenvInvC s tvs newBindings bindings) :
    envRelCompleteModel s
      { ienv with infV := nsAppend (alistToNs (newBindings.map
          (fun entry => (entry.1, ((0 : Nat), entry.2))))) ienv.infV }
      tenv (bindVarList 0 bindings tenvE) := by
  let mapped := newBindings.map
    (fun entry : MlString × InferT => (entry.1, ((0 : Nat), entry.2)))
  let mappedNs : Namespace MlString MlString (Nat × InferT) := alistToNs mapped
  rcases hbase with ⟨hinfT, hinfC, hrel⟩
  refine ⟨hinfT, hinfC, ?_⟩
  intro x tvs0 t0 hlook
  have hnum : numTvs (bindVarList 0 bindings tenvE) = numTvs tenvE :=
    Flapjack.TypeSysProps.numTvsBindVarList 0 bindings tenvE
  rw [hnum]
  cases x with
  | short id =>
    have hlv := hlook
    rw [lookupVarBindVarList bindings (.short id) tenvE tenv] at hlv
    cases hbind : holALookup bindings id with
    | some ty =>
      simp only [hbind] at hlv
      simp only [Option.some.injEq, Prod.mk.injEq] at hlv
      obtain ⟨rfl, rfl⟩ := hlv
      obtain ⟨hfree, t', hlookNew, hconv⟩ := hsimp.1 id ty hbind
      have hlookMap : mapped.lookup id = some ((0 : Nat), t') := by
        change (newBindings.map
          (fun entry => (entry.1, ((0 : Nat), entry.2)))).lookup id =
            some ((0 : Nat), t')
        rw [lookup_mapBind_local]
        have hlookNewList : newBindings.lookup id = some t' := by
          rw [← holALookup_eq_lookup]
          exact hlookNew
        simp [hlookNewList]
      have hfirst : nsLookup (mappedNs) (.short id) =
          some ((0 : Nat), t') :=
        (nsLookup_alistToNs_some (M := MlString) (N := MlString)
          (V := Nat × InferT) mapped (.short id) ((0 : Nat), t')).2
          ⟨id, rfl, hlookMap⟩
      have hns : nsLookup (nsAppend (mappedNs) ienv.infV) (.short id) =
          some ((0 : Nat), t') :=
        (nsLookup_nsAppend_some (M := MlString) (N := MlString) (V := Nat × InferT)
          (mappedNs) (.short id) ienv.infV ((0 : Nat), t')).2
          (Or.inl hfirst)
      refine ⟨⟨tvs, hfree⟩, ?_⟩
      refine ⟨0, t', hns, ?_⟩
      have hwS : tWfs s := hcompat.2.1
      refine ⟨[], by simp, ?_, ?_⟩
      · intro x hx
        simp at hx
      · intro inst hlen
        have hnil : inst = [] := List.length_eq_zero_iff.mp hlen
        subst hnil
        simp only [List.map_nil]
        simp [inferDeBruijnSubstId.1, hconv, tWalkstarIdempotent s hwS t']
    | none =>
      simp only [hbind] at hlv
      obtain ⟨hclosed, tvs2, t2, hnsBase, happrox⟩ := hrel (.short id) tvs0 t0 hlv
      have hlookNewNone : newBindings.lookup id = none := by
        cases hv : newBindings.lookup id with
        | none => rfl
        | some t' =>
          have hEq : holALookup newBindings id = some t' := by
            rw [holALookup_eq_lookup]
            exact hv
          obtain ⟨t, ht⟩ := hsimp.2 id t' hEq
          rw [hbind] at ht
          simp at ht
      have hmapLookupNone : mapped.lookup id = none := by
        change (newBindings.map
          (fun entry => (entry.1, ((0 : Nat), entry.2)))).lookup id = none
        rw [lookup_mapBind_local]
        simp [hlookNewNone]
      have hfirstNone : nsLookup mappedNs (.short id) = none := by
        change nsLookup (alistToNs mapped) (.short id) = none
        rw [nsLookup_alistToNs_none (M := MlString) (N := MlString)
          (V := Nat × InferT)]
        intro x' hx'
        cases hx'
        exact hmapLookupNone
      have hns : nsLookup (nsAppend mappedNs ienv.infV) (.short id) =
          some (tvs2, t2) :=
        (nsLookup_nsAppend_some (M := MlString) (N := MlString) (V := Nat × InferT)
          mappedNs (.short id) ienv.infV (tvs2, t2)).2
          (Or.inr ⟨hfirstNone, hnsBase, by
            intro p1 p2 hpre
            cases p1 with
            | nil => exact absurd rfl hpre.1
            | cons h t => simp [idToMods] at hpre⟩)
      refine ⟨hclosed, tvs2, t2, hns, ?_⟩
      exact tschemeApproxWeakening2 (numTvs tenvE) base
        (tvs0, unconvertT t0) (tvs2, t2) s ⟨happrox, hcompat, hdom⟩
  | long mn rest =>
    have hlv := hlook
    rw [lookupVarBindVarList bindings (.long mn rest) tenvE tenv] at hlv
    obtain ⟨hclosed, tvs2, t2, hnsBase, happrox⟩ :=
      hrel (.long mn rest) tvs0 t0 hlv
    have hnsEq : nsLookup (nsAppend mappedNs ienv.infV) (.long mn rest) =
        nsLookup ienv.infV (.long mn rest) := by
      cases ienv.infV with
      | bind vals mods => simp [mappedNs, nsAppend, alistToNs, nsLookup]
    refine ⟨hclosed, tvs2, t2, ?_, ?_⟩
    · rw [hnsEq]
      exact hnsBase
    · exact tschemeApproxWeakening2 (numTvs tenvE) base
        (tvs0, unconvertT t0) (tvs2, t2) s ⟨happrox, hcompat, hdom⟩

private theorem walkstar_eq_of_base_eq
    (s0 sx : HolFiniteMapExact Nat InferT) (a b : InferT)
    (hcompat : tCompat s0 sx) (hwSx : tWfs sx)
    (hbase : tWalkstar s0 a = tWalkstar sx b) :
    tWalkstar sx a = tWalkstar sx b := by
  have h := hcompat.2.2 a
  rw [hbase] at h
  have hidem := tWalkstarIdempotent sx hwSx b
  rw [hidem] at h
  exact h.symm

private theorem walkstar_eq_of_compat_closed
    (tvs : Nat) (s a : HolFiniteMapExact Nat InferT) (t : InferT)
    (hcompat : tCompat s a) (hwA : tWfs a)
    (hclosed : checkT tvs (fun _ => False) (tWalkstar s t)) :
    tWalkstar a t = tWalkstar s t := by
  have h1 := hcompat.2.2 t
  have h2 := tWalkstarNoVars tvs (tWalkstar s t) a ⟨hwA, hclosed⟩
  exact h1.symm.trans h2

private theorem inferPesCompleteAux
    (uvar : Nat) (ienv : Env) (tenv : TypeEnv) (tenvE : TenvValExp)
    (t1 t2 : SemanticT) (l : LocErrInfo) (t1' t2' : InferT) :
    ∀ (pes : List (Pat × AstHOL.Exp))
      (st0 : InferState) (cs0 : List (InferT × InferT))
      (s0 : HolFiniteMapExact Nat InferT),
      pes ≠ [] ∧
      ienvOk (fun k => k < uvar) ienv ∧
      uvar ≤ st0.nextUvar ∧
      tWfs st0.subst ∧
      envRelCompleteModel s0 ienv tenv tenvE ∧
      (∀ x ∈ pes, ∃ bindings : List (MlString × SemanticT),
        (patBindings x.1).Nodup ∧
        TypeP (numTvs tenvE) tenv x.1 t1 bindings ∧
        TypeE tenv (bindVarList 0 bindings tenvE) x.2 t2 ∧
        ∀ (l : LocErrInfo) (s1 : HolFiniteMapExact Nat InferT) (ienv' : Env)
          (st1 : InferState) (cs1 : List (InferT × InferT)),
          ienvOk (fun k => k < st1.nextUvar) ienv' ∧ tWfs st1.subst ∧
          st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} ∧
          subCompletion (numTvs (bindVarList 0 bindings tenvE))
            st1.nextUvar st1.subst cs1 s1 ∧
          s1.domain = {k : Nat | k < st1.nextUvar} ∧
          envRelCompleteModel s1 ienv' tenv (bindVarList 0 bindings tenvE) →
          ∃ (tBody : InferT) (st2 : InferState),
          ∃ (s2 : HolFiniteMapExact Nat InferT)
            (cs2 : List (InferT × InferT)),
            inferExpModel l ienv' x.2 st1 = (.success tBody, st2) ∧
            subCompletion (numTvs tenvE) st2.nextUvar st2.subst cs2 s2 ∧
            st2.subst.domain ⊆ {k : Nat | k < st2.nextUvar} ∧
            s2.domain = {k : Nat | k < st2.nextUvar} ∧
            tCompat s1 s2 ∧
            t2 = convertT (tWalkstar s2 tBody)) ∧
      subCompletion (numTvs tenvE) st0.nextUvar st0.subst cs0 s0 ∧
      st0.subst.domain ⊆ {k : Nat | k < st0.nextUvar} ∧
      s0.domain = {k : Nat | k < st0.nextUvar} ∧
      unconvertT t1 = tWalkstar s0 t1' ∧
      unconvertT t2 = tWalkstar s0 t2' →
      ∃ (stOut : InferState),
      ∃ (s3 : HolFiniteMapExact Nat InferT)
        (csOut : List (InferT × InferT)),
        inferPesModel l ienv pes t1' t2' st0 = (.success (), stOut) ∧
        subCompletion (numTvs tenvE) stOut.nextUvar stOut.subst csOut s3 ∧
        stOut.subst.domain ⊆ {k : Nat | k < stOut.nextUvar} ∧
        s3.domain = {k : Nat | k < stOut.nextUvar} ∧
        tCompat s0 s3 := by
  intro pes
  induction pes with
  | nil =>
    intro st0 cs0 s0 hpre
    rcases hpre with ⟨hne, _⟩
    exact absurd rfl hne
  | cons x tail ih =>
    intro st0 cs0 s0 hpre
    rcases x with ⟨p, e⟩
    rcases hpre with ⟨_hne, hienv, hleUvar, hwSt0, hrel0, hforall,
      hsub0, hdomSt0, hdomS0, hunc1, hunc2⟩
    obtain ⟨bindings, hnodupPat, htypeP, _htypeE, hbodyHyp⟩ :=
      hforall (p, e) (by simp)
    have htailForall := fun (x : Pat × AstHOL.Exp) (hx : x ∈ tail) =>
      hforall x (by simp [hx])
    have hinfT0 : ienv.infT = tenv.t := hrel0.1
    have hinfC0 : ienv.infC = tenv.c := hrel0.2.1
    have hctorTenv : tenvCtorOk tenv.c := by
      rw [← hinfC0]
      exact hienv.2.1
    have habbrevTenv : tenvAbbrevOk tenv.t := by
      rw [← hinfT0]
      exact hienv.2.2
    obtain ⟨tPat, nb, stP, sP, csP, hrunPat, hsubP, hdomStP, hdomSP,
      hcompat0P, hsimpP, hconvPat⟩ :=
      inferPComplete.1 (numTvs tenvE) tenv p t1 bindings htypeP l s0 ienv st0 cs0
        ⟨hctorTenv, hinfC0, hinfT0, habbrevTenv, hwSt0, hsub0, hdomSt0, hdomS0⟩
    have hleSt0P : st0.nextUvar ≤ stP.nextUvar :=
      inferPatternNextUvarMono.1 l ienv p st0 tPat nb stP hrunPat
    have hwStP : tWfs stP.subst :=
      inferPatternWfs.1 l ienv p st0 tPat nb stP ⟨hwSt0, hrunPat⟩
    have hwSP : tWfs sP :=
      subCompletionWfs (numTvs tenvE) stP.nextUvar stP.subst csP sP
        ⟨hwStP, hsubP⟩
    have hnodupNb : (nb.map Prod.fst).Nodup := by
      rw [← inferPatternBindings.1 l ienv p st0 tPat nb stP hrunPat]
      exact hnodupPat
    have hcheckPat := checkT_tWalkstar_pattern_local l ienv p st0 tPat nb stP
      (numTvs tenvE) csP sP hrunPat hwSt0 hsubP hdomSP
    have hdupRun : checkDups l (fun n => MlString.concat [ofString "Duplicate variable ",
        n, ofString " in pattern"]) (nb.map Prod.fst) stP = (.success (), stP) :=
      (checkDups_success l (fun n => MlString.concat [ofString "Duplicate variable ",
        n, ofString " in pattern"]) (nb.map Prod.fst) stP () stP).mpr
        ⟨rfl, hnodupNb⟩
    have hbasePat : tWalkstar s0 t1' = tWalkstar sP tPat := by
      have hunconv : unconvertT t1 = tWalkstar sP tPat := by
        rw [hconvPat]
        exact checkTEmptyUnconvertConvertId (tWalkstar sP tPat)
          (numTvs tenvE) hcheckPat
      exact hunc1.symm.trans hunconv
    have hwalkPat : tWalkstar sP t1' = tWalkstar sP tPat :=
      walkstar_eq_of_base_eq s0 sP t1' tPat hcompat0P hwSP hbasePat
    obtain ⟨stA, si1, hadd1, hnuA, _hniA, hsubA, hdomSi1, hdomStA,
      hcompSi1P, hcompPSi1, hwStA, hgroundSi1⟩ :=
      addConstraintCompletion l (numTvs tenvE) stP sP csP t1' tPat
        hwStP hsubP hdomSP hwalkPat
    have hdomSi1A : si1.domain = {k : Nat | k < stA.nextUvar} := by
      rw [hdomSi1, hdomSP, hnuA]
    let tenvEBind := bindVarList 0 bindings tenvE
    let mappedNb : List (MlString × (Nat × InferT)) := nb.map
      (fun entry : MlString × InferT => (entry.1, ((0 : Nat), entry.2)))
    let ienvBody : Env :=
      { ienv with infV := nsAppend (alistToNs mappedNb) ienv.infV }
    have hleUvarA : uvar ≤ stA.nextUvar := by
      rw [hnuA]
      exact le_trans hleUvar hleSt0P
    have hienvBase := ienvOkMore uvar stA.nextUvar ienv ⟨hienv, hleUvarA⟩
    have hpatChecksAll := (inferPatternCheckT.1 l ienv p st0 tPat nb stP hrunPat).1
    have hbindCheck : ∀ entry ∈ nb,
        checkT 0 (fun k => k < stA.nextUvar) entry.2 := by
      intro entry hentry
      simpa [hnuA] using hpatChecksAll entry hentry
    have hValBody := ienvValOk_nsAppendBindings (fun k => k < stA.nextUvar)
      ienv.infV nb ⟨hienvBase.1, hbindCheck⟩
    have hienvBody : ienvOk (fun k => k < stA.nextUvar) ienvBody := by
      refine ⟨?_, hienvBase.2.1, hienvBase.2.2⟩
      simpa [ienvBody] using hValBody
    have hsimpSi1 := simpTenvInvCMore sP (numTvs tenvE) nb bindings si1
      ⟨hsimpP, hcompPSi1⟩
    have hcompat0Si1 : tCompat s0 si1 :=
      tCompatTrans s0 sP si1 ⟨hcompat0P, hcompPSi1⟩
    have hdom0Si1 : s0.domain ⊆ si1.domain := by
      intro k hk
      rw [hdomS0] at hk
      rw [hdomSi1, hdomSP]
      simp only [Set.mem_ofPred_eq] at hk ⊢
      omega
    have hrelSi1Bind := envRelCompleteBindList si1 s0 (numTvs tenvE)
      ienv tenv tenvE bindings nb hrel0 hcompat0Si1 hdom0Si1 hsimpSi1
    have hrelSi1Bind' : envRelCompleteModel si1 ienvBody tenv tenvEBind := by
      simpa [ienvBody, tenvEBind] using hrelSi1Bind
    have hsubABind : subCompletion (numTvs tenvEBind) stA.nextUvar stA.subst csP si1 := by
      dsimp only [tenvEBind]
      rw [Flapjack.TypeSysProps.numTvsBindVarList]
      exact hsubA
    obtain ⟨tBody, stB, sB, csB, hrunBody, hsubBody, hdomStB, hdomSB,
      hcompatSi1B, hEqT2Body⟩ :=
      hbodyHyp l si1 ienvBody stA csP
        ⟨hienvBody, hwStA, hdomStA, hsubABind, hdomSi1A, hrelSi1Bind'⟩
    have hwStB : tWfs stB.subst :=
      inferExpWfs.1 l ienvBody e stA stB tBody ⟨hrunBody, hwStA⟩
    have hcheckBody := checkT_tWalkstar_exp_local l ienvBody e stA stB tBody
      (numTvs tenvE) csB sB hrunBody hienvBody.1 hwStA hsubBody hdomSB
    have hunconvBody : unconvertT t2 = tWalkstar sB tBody := by
      rw [hEqT2Body]
      exact checkTEmptyUnconvertConvertId (tWalkstar sB tBody)
        (numTvs tenvE) hcheckBody
    have hbaseBody : tWalkstar s0 t2' = tWalkstar sB tBody :=
      hunc2.symm.trans hunconvBody
    have hcompat0Si1B : tCompat s0 sB :=
      tCompatTrans s0 si1 sB ⟨hcompat0Si1, hcompatSi1B⟩
    have hwSB : tWfs sB := hcompatSi1B.2.1
    have hwalkBody : tWalkstar sB t2' = tWalkstar sB tBody :=
      walkstar_eq_of_base_eq s0 sB t2' tBody hcompat0Si1B hwSB hbaseBody
    obtain ⟨stC, si2, hadd2, hnuC, _hniC, hsubC, hdomSi2B, hdomStC,
      hcompSi2B, hcompBSi2, hwStC, hgroundSi2⟩ :=
      addConstraintCompletion l (numTvs tenvE) stB sB csB t2' tBody
        hwStB hsubBody hdomSB hwalkBody
    have hdomSi2C : si2.domain = {k : Nat | k < stC.nextUvar} := by
      rw [hdomSi2B, hdomSB, hnuC]
    have hcompat0C : tCompat s0 si2 :=
      tCompatTrans s0 sB si2 ⟨hcompat0Si1B, hcompBSi2⟩
    have hwSi2 : tWfs si2 := hcompBSi2.2.1
    have hclosed1 : checkT (numTvs tenvE) (fun _ => False) (tWalkstar s0 t1') := by
      rw [hbasePat]
      exact hcheckPat
    have hwalkSi21 : tWalkstar si2 t1' = tWalkstar s0 t1' :=
      walkstar_eq_of_compat_closed (numTvs tenvE) s0 si2 t1'
        hcompat0C hwSi2 hclosed1
    have hunc1Tail : unconvertT t1 = tWalkstar si2 t1' :=
      hunc1.trans hwalkSi21.symm
    have hclosed2 : checkT (numTvs tenvE) (fun _ => False) (tWalkstar s0 t2') := by
      rw [hbaseBody]
      exact hcheckBody
    have hwalkSi22 : tWalkstar si2 t2' = tWalkstar s0 t2' :=
      walkstar_eq_of_compat_closed (numTvs tenvE) s0 si2 t2'
        hcompat0C hwSi2 hclosed2
    have hunc2Tail : unconvertT t2 = tWalkstar si2 t2' :=
      hunc2.trans hwalkSi22.symm
    have hleSt0B : st0.nextUvar ≤ stB.nextUvar := by
      have hleA : stA.nextUvar ≤ stB.nextUvar :=
        inferExpNextUvarMono.1 l ienvBody e stA stB tBody hrunBody
      omega
    have hleUvarC : uvar ≤ stC.nextUvar := by
      rw [hnuC]
      omega
    have hdom0Si2 : s0.domain ⊆ si2.domain := by
      intro k hk
      rw [hdomS0] at hk
      rw [hdomSi2B, hdomSB]
      simp only [Set.mem_ofPred_eq] at hk ⊢
      omega
    have hrelSi2 : envRelCompleteModel si2 ienv tenv tenvE :=
      envRelCompleteTCompat s0 si2 ienv tenv tenvE
        ⟨hcompat0C, hdom0Si2, hwSi2, hrel0⟩
    cases tail with
    | nil =>
      refine ⟨stC, si2, csB, ?_, hsubC, hdomStC, hdomSi2C, hcompat0C⟩
      simp only [inferPesModel]
      rw [bindSuccess]
      refine ⟨(tPat, nb), stP, hrunPat, ?_⟩
      rw [ignoreBindSuccess]
      refine ⟨(), stP, hdupRun, ?_⟩
      rw [bindSuccess]
      refine ⟨(), stA, hadd1, ?_⟩
      rw [bindSuccess]
      refine ⟨tBody, stB, hrunBody, ?_⟩
      rw [bindSuccess]
      refine ⟨(), stC, hadd2, ?_⟩
      rw [bindSuccess]
      refine ⟨(), stC, ?_, ?_⟩
      · simp only [ret]
      · exact (retSuccess () stC () stC).mpr ⟨rfl, rfl⟩
    | cons y rest =>
      rcases y with ⟨p2, e2⟩
      have hneTail : (p2, e2) :: rest ≠ [] := by simp
      have hpreTail :
          ((p2, e2) :: rest) ≠ [] ∧
          ienvOk (fun k => k < uvar) ienv ∧
          uvar ≤ stC.nextUvar ∧
          tWfs stC.subst ∧
          envRelCompleteModel si2 ienv tenv tenvE ∧
          (∀ x ∈ (p2, e2) :: rest, ∃ bindings : List (MlString × SemanticT),
            (patBindings x.1).Nodup ∧
            TypeP (numTvs tenvE) tenv x.1 t1 bindings ∧
            TypeE tenv (bindVarList 0 bindings tenvE) x.2 t2 ∧
            ∀ (l : LocErrInfo) (s1 : HolFiniteMapExact Nat InferT) (ienv' : Env)
              (st1 : InferState) (cs1 : List (InferT × InferT)),
              ienvOk (fun k => k < st1.nextUvar) ienv' ∧ tWfs st1.subst ∧
              st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} ∧
              subCompletion (numTvs (bindVarList 0 bindings tenvE))
                st1.nextUvar st1.subst cs1 s1 ∧
              s1.domain = {k : Nat | k < st1.nextUvar} ∧
              envRelCompleteModel s1 ienv' tenv (bindVarList 0 bindings tenvE) →
              ∃ (tBody : InferT) (st2 : InferState)
                (s2 : HolFiniteMapExact Nat InferT)
                (cs2 : List (InferT × InferT)),
                inferExpModel l ienv' x.2 st1 = (.success tBody, st2) ∧
                subCompletion (numTvs tenvE) st2.nextUvar st2.subst cs2 s2 ∧
                st2.subst.domain ⊆ {k : Nat | k < st2.nextUvar} ∧
                s2.domain = {k : Nat | k < st2.nextUvar} ∧
                tCompat s1 s2 ∧
                t2 = convertT (tWalkstar s2 tBody)) ∧
          subCompletion (numTvs tenvE) stC.nextUvar stC.subst csB si2 ∧
          stC.subst.domain ⊆ {k : Nat | k < stC.nextUvar} ∧
          si2.domain = {k : Nat | k < stC.nextUvar} ∧
          unconvertT t1 = tWalkstar si2 t1' ∧
          unconvertT t2 = tWalkstar si2 t2' :=
        ⟨hneTail, hienv, hleUvarC, hwStC, hrelSi2, htailForall,
          hsubC, hdomStC, hdomSi2C, hunc1Tail, hunc2Tail⟩
      obtain ⟨stOut, s3, csOut, hrunTail, hsubOut, hdomStOut, hdomS3,
        hcompatC3⟩ := ih stC csB si2 hpreTail
      refine ⟨stOut, s3, csOut, ?_, hsubOut, hdomStOut, hdomS3, ?_⟩
      · rw [inferPesModel]
        rw [bindSuccess]
        refine ⟨(tPat, nb), stP, hrunPat, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stP, hdupRun, ?_⟩
        rw [bindSuccess]
        refine ⟨(), stA, hadd1, ?_⟩
        rw [bindSuccess]
        refine ⟨tBody, stB, hrunBody, ?_⟩
        rw [bindSuccess]
        refine ⟨(), stC, hadd2, ?_⟩
        rw [bindSuccess]
        refine ⟨(), stOut, hrunTail, ?_⟩
        exact (retSuccess () stOut () stOut).mpr ⟨rfl, rfl⟩
      · exact tCompatTrans s0 si2 s3 ⟨hcompat0C, hcompatC3⟩

/-- Original `infer_pes_complete`: a nonempty pattern-match case list that is
well typed at the two semantic types can be inferred to completion, preserving
the completion relation and compatibility. The inner environment hypothesis
quantifies the expression completeness fact for each case. It is used to infer
each case body. Explicit HOL binders come first as pes, st', constraints' and
s', followed by the free variables in first-occurrence order: uvar, ienv, tenv,
tenvE, t1, t2, t1', t2', l. Source binders `s'`, `s''`, `s'''` are renamed s0,
s1, s2, and the final existential map `s''` is named s3 in Lean. The
substitution, unification and walkstar models are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. Length note: HOL is 188 lines from the
Theorem line through QED (1500-1687). Lean is 49 lines for the tagged wrapper,
and the module with the private induction proof and helpers is 680 lines
(about 3.6x including helpers), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "infer_pes_complete"
  (fmap_as_finite_support_relation := [InferState.subst, s0, s1])
  (fmap_as_finite_support_existentials := [s2, s3])]
theorem inferPesComplete
    (pes : List (Pat × AstHOL.Exp))
    (st0 : InferState) (cs0 : List (InferT × InferT))
    (s0 : HolFiniteMapExact Nat InferT)
    (uvar : Nat) (ienv : Env) (tenv : TypeEnv) (tenvE : TenvValExp)
    (t1 t2 : SemanticT) (t1' t2' : InferT) (l : LocErrInfo)
    (h : pes ≠ [] ∧
      ienvOk (fun k => k < uvar) ienv ∧
      uvar ≤ st0.nextUvar ∧
      tWfs st0.subst ∧
      envRelCompleteModel s0 ienv tenv tenvE ∧
      (∀ x ∈ pes, ∃ bindings : List (MlString × SemanticT),
        (patBindings x.1).Nodup ∧
        TypeP (numTvs tenvE) tenv x.1 t1 bindings ∧
        TypeE tenv (bindVarList 0 bindings tenvE) x.2 t2 ∧
        ∀ (l : LocErrInfo) (s1 : HolFiniteMapExact Nat InferT) (ienv' : Env)
          (st1 : InferState) (cs1 : List (InferT × InferT)),
          ienvOk (fun k => k < st1.nextUvar) ienv' ∧ tWfs st1.subst ∧
          st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} ∧
          subCompletion (numTvs (bindVarList 0 bindings tenvE))
            st1.nextUvar st1.subst cs1 s1 ∧
          s1.domain = {k : Nat | k < st1.nextUvar} ∧
          envRelCompleteModel s1 ienv' tenv (bindVarList 0 bindings tenvE) →
          ∃ (tBody : InferT) (st2 : InferState),
          ∃ (s2 : HolFiniteMapExact Nat InferT)
            (cs2 : List (InferT × InferT)),
            inferExpModel l ienv' x.2 st1 = (.success tBody, st2) ∧
            subCompletion (numTvs tenvE) st2.nextUvar st2.subst cs2 s2 ∧
            st2.subst.domain ⊆ {k : Nat | k < st2.nextUvar} ∧
            s2.domain = {k : Nat | k < st2.nextUvar} ∧
            tCompat s1 s2 ∧
            t2 = convertT (tWalkstar s2 tBody)) ∧
      subCompletion (numTvs tenvE) st0.nextUvar st0.subst cs0 s0 ∧
      st0.subst.domain ⊆ {k : Nat | k < st0.nextUvar} ∧
      s0.domain = {k : Nat | k < st0.nextUvar} ∧
      unconvertT t1 = tWalkstar s0 t1' ∧
      unconvertT t2 = tWalkstar s0 t2') :
      ∃ (stOut : InferState),
      ∃ (s3 : HolFiniteMapExact Nat InferT)
        (csOut : List (InferT × InferT)),
        inferPesModel l ienv pes t1' t2' st0 = (.success (), stOut) ∧
        subCompletion (numTvs tenvE) stOut.nextUvar stOut.subst csOut s3 ∧
        stOut.subst.domain ⊆ {k : Nat | k < stOut.nextUvar} ∧
        s3.domain = {k : Nat | k < stOut.nextUvar} ∧
        tCompat s0 s3 :=
  inferPesCompleteAux uvar ienv tenv tenvE t1 t2 l t1' t2'
    pes st0 cs0 s0 h

end Flapjack.Compiler.Inference.InferEComplete
