module

public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.TypeSysProps.Freevars
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSysProps.Environment
public import Flapjack.NamespaceProps.AlistLookup
public import Flapjack.NamespaceProps.AppendLookup
public import Flapjack.FiniteMap.AlistExact.LookupAgreement

@[expose] public section

/-! Soundness prerequisites for the inference/declarative environment relation. -/
namespace Flapjack.Compiler.Inference.EnvRel
open Flapjack.NamespaceHOL Flapjack.TypeSystemHOL Flapjack.TypeSoundInvariants
  Flapjack.Compiler.Inference.Infer Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Unify Flapjack.Basis.Pure.MlString
  Flapjack.TypeSysProps

private theorem finiteMapParamWitnessSound (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical map parameter witness for soundness lookup failure. -/
theorem holFmapAsFiniteSupportParamWitness_envRelSoundLookupNone_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_sound_lookup_none`: a missing declarative lookup has no
inference counterpart in the soundness relation. The relation uses
tschemeApproxModel whose normalizer agrees with HOL only on well-formed
substitutions. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_sound_lookup_none"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelSoundLookupNone (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (tenv : TypeEnv) (s : HolFiniteMapExact Nat InferT) (tenvE : TenvValExp)
    (id : Ident MlString MlString)
    (h : envRelSoundModel s ienv tenv tenvE ∧ lookupVar id tenvE tenv = none) :
    nsLookup ienv.infV id = none := by
  rcases h with ⟨hrel, hlook⟩
  unfold envRelSoundModel at hrel
  rcases hrel with ⟨_, _, hall⟩
  cases hsrc : nsLookup ienv.infV id with
  | none => rfl
  | some ts =>
    obtain ⟨tvs, t, _, hlookSome, _⟩ := hall id ts hsrc
    rw [hlook] at hlookSome
    simp at hlookSome

/-- The canonical map parameter witness for soundness lookup success. -/
theorem holFmapAsFiniteSupportParamWitness_envRelSoundLookupSome_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_sound_lookup_some`: a successful inference lookup has
the expected declarative counterpart in the soundness relation. The relation
uses tschemeApproxModel whose normalizer agrees with HOL only on well-formed
substitutions. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_sound_lookup_some"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelSoundLookupSome (id : Ident MlString MlString) (ts : Nat × InferT)
    (s : HolFiniteMapExact Nat InferT) (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (tenv : TypeEnv) (tenvE : TenvValExp)
    (h : nsLookup ienv.infV id = some ts ∧ envRelSoundModel s ienv tenv tenvE) :
    ∃ tvs' t', checkFreevars (tvs' + numTvs tenvE) [] t' = true ∧
      lookupVar id tenvE tenv = some (tvs', t') ∧
      tschemeApproxModel (numTvs tenvE) s ts (tvs', unconvertT t') := by
  rcases h with ⟨hlook, hrel⟩
  unfold envRelSoundModel at hrel
  rcases hrel with ⟨_, _, hall⟩
  exact hall id ts hlook

private theorem lookupVarBindTvarEmptyLocal (x : Ident MlString MlString)
    (tvs : Nat) (tenv : TypeEnv) :
    lookupVar x (bindTvar tvs TenvValExp.empty) tenv =
      lookupVar x TenvValExp.empty tenv := by
  have hE : lookupVarE x (bindTvar tvs TenvValExp.empty) = none := by
    cases x with
    | short name =>
      cases tvs with
      | zero => simpa [bindTvar] using lookupVarEEmpty (.short name)
      | succ n => simp [bindTvar, lookupVarE, tveLookup]
    | long mn rest => simp [lookupVarE]
  unfold lookupVar
  rw [hE, lookupVarEEmpty]

/-- The canonical map parameter witness for the type-variable extension. -/
theorem holFmapAsFiniteSupportParamWitness_envRelSoundExtendTvs_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_sound_extend_tvs`: binding type variables in the local
declarative environment preserves the soundness relation. The relation uses
tschemeApproxModel whose normalizer agrees with HOL only on well-formed
substitutions. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_sound_extend_tvs"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelSoundExtendTvs {α : Type} (s : HolFiniteMapExact Nat InferT)
    (ienv : Flapjack.Compiler.Inference.Infer.Env) (tenv : TypeEnv)
    (_bindings : α) (tvs : Nat)
    (h : tWfs s ∧ envRelSoundModel s ienv tenv TenvValExp.empty) :
    envRelSoundModel s ienv tenv (bindTvar tvs TenvValExp.empty) := by
  rcases h with ⟨hw, hrel⟩
  unfold envRelSoundModel at hrel ⊢
  rcases hrel with ⟨h1, h2, hall⟩
  refine ⟨h1, h2, ?_⟩
  intro x ts hlook
  obtain ⟨tvs', t', hcheck, hvarlook, happrox⟩ := hall x ts hlook
  have hcheck' : checkFreevars tvs' [] t' = true := by simpa [numTvs] using hcheck
  have hnum : numTvs (bindTvar tvs TenvValExp.empty) = tvs := by
    cases tvs with
    | zero => simp [bindTvar, numTvs]
    | succ n => simp [bindTvar, numTvs]
  refine ⟨tvs', t', ?_, ?_, ?_⟩
  · rw [hnum]
    exact checkFreevarsAdd tvs' [] t' hcheck' (tvs' + tvs) (Nat.le_add_right tvs' tvs)
  · rw [lookupVarBindTvarEmptyLocal]
    exact hvarlook
  · rw [hnum]
    have ha : tschemeApproxModel 0 s ts (tvs', unconvertT t') := by
      simpa [numTvs] using happrox
    exact tschemeApproxWeakening 0 tvs s s ts (tvs', unconvertT t')
      ⟨ha, hw, HolFiniteMapExact.submap_refl s, Nat.zero_le tvs⟩

private theorem lookupVarBindNameSame (x : MlString) (t : SemanticT)
    (tenvE : TenvValExp) (tenv : TypeEnv) :
    lookupVar (.short x) (.bindName x 0 t tenvE) tenv = some (0, t) := by
  simp [lookupVar, lookupVarE, tveLookup, deBruijnInc_zero.1]

private theorem nsLookup_nsBind_long (x : MlString) (v : Nat × InferT)
    (env : Namespace MlString MlString (Nat × InferT))
    (mn : MlString) (rest : Ident MlString MlString) :
    nsLookup (nsBind x v env) (.long mn rest) = nsLookup env (.long mn rest) := by
  cases env with
  | bind vals mods => rfl

private theorem lookupVarBindNameOther (name x : MlString) (t : SemanticT)
    (tenvE : TenvValExp) (tenv : TypeEnv) (hne : name ≠ x) :
    lookupVar (.short name) (.bindName x 0 t tenvE) tenv =
      lookupVar (.short name) tenvE tenv := by
  have hx : x ≠ name := fun h => hne h.symm
  simp [lookupVar, lookupVarE, tveLookup, hx]

/-- The canonical map parameter witness for extending the soundness relation
with one term binding. -/
theorem holFmapAsFiniteSupportParamWitness_envRelSoundExtend0_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_sound_extend0`: binding one checked term in the
inference and declarative environments preserves the soundness relation. The
relation uses tschemeApproxModel whose normalizer agrees with HOL only on
well-formed substitutions; this theorem carries the t_wfs s premise. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_sound_extend0"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelSoundExtend0 (s : HolFiniteMapExact Nat InferT) (x : MlString)
    (t : InferT) (ienv : Flapjack.Compiler.Inference.Infer.Env) (tenv : TypeEnv)
    (tenvE : TenvValExp)
    (h : envRelSoundModel s ienv tenv tenvE ∧ tWfs s ∧
      checkT (numTvs tenvE) (fun k => k ∈ s.domain) t ∧
      (∀ uv, uv ∈ s.domain →
        checkT (numTvs tenvE) (fun _ => False) (tWalkstar s (.uvar uv)))) :
    envRelSoundModel s { ienv with infV := nsBind x (0, t) ienv.infV } tenv
      (.bindName x 0 (convertT (tWalkstar s t)) tenvE) := by
  rcases h with ⟨hrel, hw, hcheck, hwalk⟩
  unfold envRelSoundModel at hrel ⊢
  rcases hrel with ⟨h1, h2, hall⟩
  refine ⟨h1, h2, ?_⟩
  intro id ts hlook
  cases id with
  | short name =>
    by_cases same : name = x
    · subst name
      have hfound := nsLookup_nsBind.1 x (0, t) ienv.infV
      rw [hfound] at hlook
      have hts : ts = (0, t) := (Option.some.inj hlook).symm
      subst ts
      have hwalkT : checkT (numTvs tenvE) (fun _ => False) (tWalkstar s t) :=
        checkTWalkstar.1 t (numTvs tenvE) s ⟨hw, hcheck, hwalk⟩
      have hconv : unconvertT (convertT (tWalkstar s t)) = tWalkstar s t :=
        checkTEmptyUnconvertConvertId (tWalkstar s t) (numTvs tenvE) hwalkT
      have hfree : checkFreevars (numTvs tenvE) [] (convertT (tWalkstar s t)) = true :=
        checkTToCheckFreevars (numTvs tenvE) (fun _ => False)
          (tWalkstar s t) hwalkT
      refine ⟨0, convertT (tWalkstar s t), ?_, ?_, ?_⟩
      · simpa [numTvs] using hfree
      · exact lookupVarBindNameSame x (convertT (tWalkstar s t)) tenvE tenv
      · have happrox := tschemeApproxZero (numTvs tenvE) s t hw
        simpa [numTvs, hconv] using happrox
    · have hneIdent : (Ident.short name : Ident MlString MlString) ≠ .short x := by
        intro hEq
        cases hEq
        exact same rfl
      have hlook' : nsLookup ienv.infV (.short name) = some ts := by
        rw [nsLookup_nsBind.2 (.short name) x (0, t) ienv.infV hneIdent] at hlook
        exact hlook
      obtain ⟨tvs', t', hcheck', hvarlook, happrox⟩ := hall (.short name) ts hlook'
      refine ⟨tvs', t', ?_, ?_, ?_⟩
      · simpa [numTvs] using hcheck'
      · rw [lookupVarBindNameOther name x (convertT (tWalkstar s t)) tenvE tenv same]
        exact hvarlook
      · simpa [numTvs] using happrox
  | long mn rest =>
    rw [nsLookup_nsBind_long x (0, t) ienv.infV mn rest] at hlook
    have hlook' : nsLookup ienv.infV (.long mn rest) = some ts := hlook
    obtain ⟨tvs', t', hcheck', hvarlook, happrox⟩ := hall (.long mn rest) ts hlook'
    refine ⟨tvs', t', ?_, ?_, ?_⟩
    · simpa [numTvs] using hcheck'
    · simpa [lookupVar, lookupVarE] using hvarlook
    · simpa [numTvs] using happrox

end Flapjack.Compiler.Inference.EnvRel
