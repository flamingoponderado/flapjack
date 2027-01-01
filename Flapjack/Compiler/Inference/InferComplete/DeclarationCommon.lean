module

public import Flapjack.Compiler.Inference.InferSound
public import Flapjack.Compiler.Inference.InferSound.Declaration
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

@[expose] public section

/-! Shared helpers for canonical declaration completeness. -/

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

theorem alistToNs_mod_none_iff {N V : Type} (l : List (N × V))
    (path : List MlString) :
    nsLookupMod (alistToNs (ModuleName := MlString) l) path = none ↔ path ≠ [] := by
  cases path with
  | nil => simp [nsLookupMod]
  | cons mn rest => simp [nsLookupMod_alistToNs]

theorem alistToNs_mod_equiv {N V1 V2 : Type} (l1 : List (N × V1)) (l2 : List (N × V2)) :
    ∀ path : List MlString,
      nsLookupMod (alistToNs (ModuleName := MlString) l1) path = none ↔
        nsLookupMod (alistToNs (ModuleName := MlString) l2) path = none := by
  intro path
  rw [alistToNs_mod_none_iff]
  rw [alistToNs_mod_none_iff]

theorem zipWith_eq_map_zip {α β γ : Type} (f : α → β → γ) :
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

theorem zipWalkOutput (l : List (MlString × InferT))
    (s : HolFiniteMapExact Nat InferT) (numTvs : Nat) :
    List.zip (l.map Prod.fst)
        (((l.map Prod.snd).map (tWalkstar s)).map (fun t => (numTvs, t))) =
      l.map (fun entry => (entry.1, (numTvs, tWalkstar s entry.2))) := by
  induction l with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, ty⟩
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
    exact ⟨trivial, ih⟩

theorem zipFunsOut {α β γ : Type} (funs : List (α × β × γ))
    (uvars : List InferT) (s : HolFiniteMapExact Nat InferT) (numGen : Nat)
    (h : uvars.length = funs.length) :
    List.zipWith (fun entry t => (entry.1, (numGen, t))) funs
        (uvars.map (tWalkstar s)) =
      ((funs.map Prod.fst).zip uvars).map
        (fun p : α × InferT => (p.1, (numGen, tWalkstar s p.2))) := by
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
      simp only [List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons,
        List.cons.injEq, true_and]
      exact ih us h

/-- Pointwise instances pass through the two mapped binding lists. -/
theorem every2MapMember {α β γ : Type} {rel : β → γ → Prop}
    {f : α → β} {g : α → γ} {xs : List α} (h : every2 rel (xs.map f) (xs.map g)) :
    ∀ x ∈ xs, rel (f x) (g x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    cases h with
    | cons head tail =>
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact head
      · exact ih tail y hmem

/-- Build the canonical declaration-completeness conclusion for a declaration. -/
def declGoal (n : Nat) (env : TypeEnv) (d : Dec) (count : Nat) (out : TypeEnv) :
    Prop :=
  ∀ (ienv : Env) (st1 : InferState),
    envRelModel env ienv ∧
      infSetTidsIenv (fun id => id < n) ienv ∧
      st1.nextId = n ∧ Infer.startTypeId ≤ n →
    ∃ (ienv' : Env) (st2 : InferState),
      envRelModel out ienv' ∧
      st2.nextId = st1.nextId + count ∧
      inferDeclModel ienv d st1 = (.success ienv', st2)

/-- Build the canonical declaration-list completeness conclusion. -/
def declsGoal (n : Nat) (env : TypeEnv) (ds : List Dec) (count : Nat)
    (out : TypeEnv) : Prop :=
  ∀ (ienv : Env) (st1 : InferState),
    envRelModel env ienv ∧
      infSetTidsIenv (fun id => id < n) ienv ∧
      st1.nextId = n ∧ Infer.startTypeId ≤ n →
    ∃ (ienv' : Env) (st2 : InferState),
      envRelModel out ienv' ∧
      st2.nextId = st1.nextId + count ∧
      inferDeclsModel ienv ds st1 = (.success ienv', st2)

/-- Soundness and completeness models for a declaration output environment
built from a common list of inferred bindings. -/
theorem envRelOutputSoundComplete (L : List (MlString × InferT))
    (hnd : (L.map Prod.fst).Nodup)
    (sInf sDecl : HolFiniteMapExact Nat InferT) (numInf tvsDecl : Nat)
    (hcheckInf : ∀ e ∈ L,
      checkT numInf (fun _ => False) (tWalkstar sInf e.2))
    (hcheckDecl : ∀ e ∈ L,
      checkT tvsDecl (fun _ => False) (tWalkstar sDecl e.2))
    (hinstSound : ∀ e ∈ L,
      tschemeInst (numInf, convertT (tWalkstar sInf e.2))
        (tvsDecl, convertT (tWalkstar sDecl e.2)))
    (hinstComplete : ∀ e ∈ L,
      tschemeInst (tvsDecl, convertT (tWalkstar sDecl e.2))
        (numInf, convertT (tWalkstar sInf e.2))) :
    let LInf : List (MlString × (Nat × InferT)) :=
      L.map (fun e => (e.1, (numInf, tWalkstar sInf e.2)))
    let LDecl : List (MlString × (Nat × SemanticT)) :=
      L.map (fun e => (e.1, (tvsDecl, convertT (tWalkstar sDecl e.2))))
    let outIenv : Env := ⟨alistToNs LInf, nsEmpty, nsEmpty⟩
    let outDecl : TypeEnv :=
      ⟨alistToNs LDecl, nsEmpty, nsEmpty⟩
    envRelSoundModel HolFiniteMapExact.holEmpty outIenv outDecl .empty ∧
      envRelCompleteModel HolFiniteMapExact.holEmpty outIenv outDecl .empty ∧
      (∀ path : List MlString,
        nsLookupMod outIenv.infV path = none ↔
          nsLookupMod outDecl.v path = none) := by
  intro LInf LDecl outIenv outDecl
  have hndInf : (LInf.map Prod.fst).Nodup := by
    simpa only [LInf, List.map_map, Function.comp_def, Prod.mk.eta] using hnd
  have hndDecl : (LDecl.map Prod.fst).Nodup := by
    simpa only [LDecl, List.map_map, Function.comp_def, Prod.mk.eta] using hnd
  have hpath : ∀ path : List MlString,
      nsLookupMod outIenv.infV path = none ↔
        nsLookupMod outDecl.v path = none := by
    intro path
    simpa only [outIenv, outDecl] using alistToNs_mod_equiv LInf LDecl path
  have hsound : envRelSoundModel HolFiniteMapExact.holEmpty outIenv outDecl .empty := by
    unfold envRelSoundModel
    refine ⟨rfl, rfl, ?_⟩
    intro x ts hlook
    cases x with
    | short name =>
      have hlook' := (nsLookup_alistToNs_some LInf (.short name) ts).1 hlook
      rcases hlook' with ⟨key, hkey, hlookList⟩
      simp only [Ident.short.injEq] at hkey
      subst key
      have hmemList : (name, ts) ∈ LInf :=
        Flapjack.Misc.lookupMem LInf name ts hlookList
      simp only [LInf, List.mem_map] at hmemList
      rcases hmemList with ⟨entry, hentry, hpair⟩
      rcases entry with ⟨ename, orig⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hmemDecl : (ename, (tvsDecl, convertT (tWalkstar sDecl orig))) ∈ LDecl := by
        simp only [LDecl, List.mem_map]
        exact ⟨(ename, orig), hentry, rfl⟩
      have hlookDeclList : LDecl.lookup ename =
          some (tvsDecl, convertT (tWalkstar sDecl orig)) :=
        Flapjack.Misc.listLookupOfMemNodup LDecl ename
          (tvsDecl, convertT (tWalkstar sDecl orig)) hmemDecl hndDecl
      have hlookDeclVar : lookupVar (.short ename) .empty outDecl =
          some (tvsDecl, convertT (tWalkstar sDecl orig)) := by
        simp only [outDecl, alistToNs]
        exact hlookDeclList
      have hfree := checkTToCheckFreevars tvsDecl (fun _ => False)
        (tWalkstar sDecl orig) (hcheckDecl (ename, orig) hentry)
      have hinst := hinstSound (ename, orig) hentry
      have happrox := tschemeInstToApprox numInf
        (convertT (tWalkstar sInf orig))
        tvsDecl (convertT (tWalkstar sDecl orig)) hinst
      have hunconv := checkTEmptyUnconvertConvertId (tWalkstar sInf orig) numInf
        (hcheckInf (ename, orig) hentry)
      refine ⟨tvsDecl, convertT (tWalkstar sDecl orig), ?_, ?_, ?_⟩
      · simpa [numTvs] using hfree
      · exact hlookDeclVar
      · simpa only [hunconv, numTvs] using happrox
    | long mn rest =>
      have hnone : nsLookup outIenv.infV (.long mn rest) = none := by
        simp [outIenv, alistToNs, nsLookup]
      rw [hnone] at hlook
      cases hlook
  have hcomplete : envRelCompleteModel HolFiniteMapExact.holEmpty outIenv outDecl .empty := by
    unfold envRelCompleteModel
    refine ⟨rfl, rfl, ?_⟩
    intro x tvs t hlookVar
    cases x with
    | short name =>
      simp only [outDecl, alistToNs] at hlookVar
      have hmemList : (name, (tvs, t)) ∈ LDecl :=
        Flapjack.Misc.lookupMem LDecl name (tvs, t) hlookVar
      simp only [LDecl, List.mem_map] at hmemList
      rcases hmemList with ⟨entry, hentry, hpair⟩
      rcases entry with ⟨ename, orig⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl, rfl⟩
      have hfree := checkTToCheckFreevars tvsDecl (fun _ => False)
        (tWalkstar sDecl orig) (hcheckDecl (ename, orig) hentry)
      have hmemInf : (ename, (numInf, tWalkstar sInf orig)) ∈ LInf := by
        simp only [LInf, List.mem_map]
        exact ⟨(ename, orig), hentry, rfl⟩
      have hlookInfList : LInf.lookup ename =
          some (numInf, tWalkstar sInf orig) :=
        Flapjack.Misc.listLookupOfMemNodup LInf ename
          (numInf, tWalkstar sInf orig) hmemInf hndInf
      have hlookInfNs : nsLookup outIenv.infV (.short ename) =
          some (numInf, tWalkstar sInf orig) := by
        exact (nsLookup_alistToNs_some LInf (.short ename)
          (numInf, tWalkstar sInf orig)).2 ⟨ename, rfl, hlookInfList⟩
      have hinst := hinstComplete (ename, orig) hentry
      have happrox := tschemeInstToApprox tvsDecl
        (convertT (tWalkstar sDecl orig))
        numInf (convertT (tWalkstar sInf orig)) hinst
      have hunconv := checkTEmptyUnconvertConvertId (tWalkstar sInf orig) numInf
        (hcheckInf (ename, orig) hentry)
      refine ⟨⟨tvsDecl, by simpa using hfree⟩, numInf,
        tWalkstar sInf orig, hlookInfNs, ?_⟩
      simpa only [hunconv, numTvs] using happrox
    | long mn rest =>
      have hnone : lookupVar (.long mn rest) .empty outDecl = none := by
        simp [lookupVar, lookupVarEEmpty, outDecl, nsLookup, alistToNs]
      rw [hnone] at hlookVar
      cases hlookVar
  exact ⟨hsound, hcomplete, hpath⟩

end Flapjack.Compiler.Inference.InferComplete
