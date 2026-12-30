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
substitutions.
Length note: HOL is 19 lines from the Theorem line through QED; Lean is 39
lines including helpers (2.1x). -/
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
well-formed substitutions; this theorem carries the t_wfs s premise.
Length note: HOL is 31 lines from the Theorem line through QED; Lean is 71
lines including helpers (2.3x). -/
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

/-- The canonical map parameter witness for completeness lookup failure. -/
theorem holFmapAsFiniteSupportParamWitness_envRelCompleteLookupNone_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_complete_lookup_none`: a missing inference identifier has
no declarative counterpart in the completeness relation. The relation uses
tschemeApproxModel whose normalizer agrees with HOL only on well-formed
substitutions. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_complete_lookup_none"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelCompleteLookupNone (ienv : Env) (tenv : TypeEnv)
    (s : HolFiniteMapExact Nat InferT) (tenvE : TenvValExp)
    (x : Ident MlString MlString)
    (h : envRelCompleteModel s ienv tenv tenvE ∧ nsLookup ienv.infV x = none) :
    nsLookup tenv.v x = none := by
  rcases h with ⟨hrel, hlook⟩
  unfold envRelCompleteModel at hrel
  rcases hrel with ⟨_, _, hall⟩
  cases hv : lookupVarE x tenvE with
  | some v =>
    obtain ⟨tvs, t⟩ := v
    have hlv : lookupVar x tenvE tenv = some (tvs, t) := by
      simp [lookupVar, hv]
    obtain ⟨_, _, hsome, _⟩ := (hall x tvs t hlv).2
    rw [hlook] at hsome
    simp at hsome
  | none =>
    cases hns : nsLookup tenv.v x with
    | none => rfl
    | some p =>
      obtain ⟨tvs, t⟩ := p
      have hlv : lookupVar x tenvE tenv = some (tvs, t) := by
        simp [lookupVar, hv, hns]
      obtain ⟨_, _, hsome, _⟩ := (hall x tvs t hlv).2
      rw [hlook] at hsome
      simp at hsome

private theorem lookupMapPairSame {α β γ : Type} [BEq α] [LawfulBEq α]
    (bindings : List (α × β)) (f : β → γ) (key : α) :
    (bindings.map (fun p => (p.1, f p.2))).lookup key =
      (bindings.lookup key).map f := by
  induction bindings with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    cases hbeq : (key == k) with
    | true => simp [List.lookup_cons, hbeq]
    | false => simp [List.lookup_cons, hbeq, ih]

/-- The canonical map parameter witness for merging checked bindings. -/
theorem holFmapAsFiniteSupportParamWitness_envRelSoundMerge0_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_sound_merge0`: appending checked term bindings to the
inference environment and their converted normalisations to the declarative
local environment preserves the soundness relation. The relation uses
tschemeApproxModel whose normalizer is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice; this theorem carries t_wfs s.
Length note: HOL is 51 lines from the Theorem line through QED; Lean is 122
lines including helpers (2.4x). -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_sound_merge0"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelSoundMerge0 (s : HolFiniteMapExact Nat InferT) (ienv : Env)
    (bindings : List (MlString × InferT)) (tenv : TypeEnv) (tenvE : TenvValExp)
    (h : tWfs s ∧
      (∀ uv, uv ∈ s.domain →
        checkT (numTvs tenvE) (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      (∀ p ∈ bindings, checkT 0 (fun k => k ∈ s.domain) p.2) ∧
      envRelSoundModel s ienv tenv tenvE) :
    envRelSoundModel s
      { ienv with
        infV :=
          nsAppend
            (alistToNs (bindings.map (fun p => (p.1, (0, p.2)))))
            ienv.infV }
      tenv (bindVarList 0 (convertEnv s bindings) tenvE) := by
  rcases h with ⟨hw, hwalk, hbind, hrel⟩
  unfold envRelSoundModel at hrel ⊢
  rcases hrel with ⟨h1, h2, hall⟩
  refine ⟨h1, h2, ?_⟩
  intro x ts hlook
  have hnum : numTvs (bindVarList 0 (convertEnv s bindings) tenvE) = numTvs tenvE :=
    numTvs_bindVarList 0 (convertEnv s bindings) tenvE
  rw [hnum]
  have hdisj := (nsLookup_nsAppend_some
    (alistToNs (bindings.map (fun p => (p.1, (0, p.2))))) x ienv.infV ts).mp hlook
  rcases hdisj with hfrom | ⟨hnot, hlookOld, _⟩
  · rw [nsLookup_alistToNs_some] at hfrom
    rcases hfrom with ⟨key', hxeq, hmapLook⟩
    cases hxeq
    have hmap : (bindings.lookup key').map (fun t : InferT => ((0 : Nat), t)) = some ts := by
      rw [← lookupMapPairSame bindings (fun t : InferT => ((0 : Nat), t)) key']
      exact hmapLook
    cases hb : bindings.lookup key' with
    | none => simp [hb] at hmap
    | some t =>
      simp [hb] at hmap
      have hts : ts = ((0 : Nat), t) := hmap.symm
      subst ts
      have hbhol : Flapjack.holALookup bindings key' = some t := by
        rw [Flapjack.holALookup_eq_lookup, hb]
      have hmem : (key', t) ∈ bindings :=
        Flapjack.holALookup_member bindings key' t hbhol
      have ht0 : checkT 0 (fun k => k ∈ s.domain) t := hbind (key', t) hmem
      have htnum : checkT (numTvs tenvE) (fun k => k ∈ s.domain) t := by
        have h := checkTMore2.1 t 0 (fun k => k ∈ s.domain) ht0 (numTvs tenvE)
        simpa using h
      have hwalked : checkT (numTvs tenvE) (fun _ => False) (tWalkstar s t) :=
        checkTWalkstar.1 t (numTvs tenvE) s ⟨hw, htnum, hwalk⟩
      have hfree : checkFreevars (0 + numTvs tenvE) []
          (convertT (tWalkstar s t)) = true := by
        simpa using checkTToCheckFreevars (numTvs tenvE) (fun _ => False)
          (tWalkstar s t) hwalked
      have hconvLook : Flapjack.holALookup (convertEnv s bindings) key' =
          some (convertT (tWalkstar s t)) := by
        unfold convertEnv
        rw [Flapjack.holALookup_map_keyPreserving bindings
          (fun p : MlString × InferT => (p.1, convertT (tWalkstar s p.2))) key'
          (by
            intro p hp
            rfl)]
        rw [hbhol]
        rfl
      have hlookNew : lookupVar (.short key')
          (bindVarList 0 (convertEnv s bindings) tenvE) tenv =
          some (0, convertT (tWalkstar s t)) := by
        simp only [lookupVar, lookupVarE]
        rw [tveLookup_bvl key' 0 0 (convertEnv s bindings) tenvE]
        rw [hconvLook]
        simp [deBruijnInc_zero.1]
      have hconvWalk : unconvertT (convertT (tWalkstar s t)) = tWalkstar s t :=
        checkTEmptyUnconvertConvertId (tWalkstar s t) (numTvs tenvE) hwalked
      refine ⟨0, convertT (tWalkstar s t), ?_, hlookNew, ?_⟩
      · simpa using hfree
      · rw [hconvWalk]
        exact tschemeApproxZero (numTvs tenvE) s t hw
  · obtain ⟨tvs', t', hcheck, hvarlook, happrox⟩ := hall x ts hlookOld
    have hlookSame : lookupVar x (bindVarList 0 (convertEnv s bindings) tenvE) tenv =
        lookupVar x tenvE tenv := by
      cases x with
      | short name =>
        have hnone : (bindings.map (fun p => (p.1, (0, p.2)))).lookup name = none :=
          (nsLookup_alistToNs_none
            (bindings.map (fun p => (p.1, (0, p.2)))) (.short name)).mp hnot name rfl
        have hnoneMap : (bindings.lookup name).map
            (fun t : InferT => ((0 : Nat), t)) = none := by
          rw [← lookupMapPairSame bindings (fun t : InferT => ((0 : Nat), t)) name]
          exact hnone
        have hnoneBind : bindings.lookup name = none := by
          cases hb : bindings.lookup name with
          | none => rfl
          | some t => simp [hb] at hnoneMap
        have hnoneHol : Flapjack.holALookup bindings name = none := by
          rw [Flapjack.holALookup_eq_lookup, hnoneBind]
        have hnoneConv : Flapjack.holALookup
            (bindings.map (fun p : MlString × InferT =>
              (p.1, convertT (tWalkstar s p.2)))) name = none := by
          rw [Flapjack.holALookup_map_keyPreserving bindings
            (fun p : MlString × InferT => (p.1, convertT (tWalkstar s p.2))) name
            (by
              intro p hp
              rfl)]
          rw [hnoneHol]
          rfl
        simp only [lookupVar, lookupVarE, convertEnv]
        rw [tveLookup_bvl name 0 0
          (bindings.map (fun p : MlString × InferT =>
            (p.1, convertT (tWalkstar s p.2)))) tenvE]
        rw [hnoneConv]
      | long mn rest =>
        simp only [lookupVar, lookupVarE]
    rw [hlookSame]
    refine ⟨tvs', t', hcheck, hvarlook, happrox⟩

private theorem existsOfMemZipWith {α β γ : Type} {f : α → β → γ}
    {xs : List α} {ys : List β} {z : γ}
    (h : z ∈ List.zipWith f xs ys) :
    ∃ a b, a ∈ xs ∧ b ∈ ys ∧ z = f a b := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | ht
      · exact ⟨a, b, by simp, by simp, rfl⟩
      · obtain ⟨a', b', ha, hb, hz⟩ := ih ht
        exact ⟨a', b', by simp [ha], by simp [hb], hz⟩

/-- The canonical map parameter witness for merging the letrec environment. -/
theorem holFmapAsFiniteSupportParamWitness_envRelESoundLetrecMerge0_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_e_sound_letrec_merge0`: the letrec inference environment
and its converted declarative bindings preserve soundness. The relation uses
tschemeApproxModel whose normalizer is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice; this theorem carries t_wfs s. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_e_sound_letrec_merge0"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelESoundLetrecMerge0 {α β : Type}
    (funs : List (MlString × α × β)) (ienv : Env) (tenv : TypeEnv)
    (tenvE : TenvValExp) (s : HolFiniteMapExact Nat InferT) (uvs : Nat)
    (h : tWfs s ∧
      (∀ uv, uv ∈ s.domain →
        checkT (numTvs tenvE) (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      {k : Nat | k < uvs + funs.length} ⊆ s.domain ∧
      envRelSoundModel s ienv tenv tenvE) :
    envRelSoundModel s
      { ienv with
        infV :=
          nsAppend
            (alistToNs
              (List.zipWith (fun p uvar => (p.1, (0, uvar))) funs
                ((List.range funs.length).map
                  (fun n => InferT.uvar (uvs + n)))))
            ienv.infV }
      tenv
      (bindVarList 0
        (List.zipWith (fun p t => (p.1, t)) funs
          ((List.range funs.length).map
            (fun n => convertT (tWalkstar s (InferT.uvar (uvs + n)))))) tenvE) := by
  rcases h with ⟨hw, hwalk, hsub, hrel⟩
  let uvars : List InferT :=
    (List.range funs.length).map (fun n => InferT.uvar (uvs + n))
  let bindings : List (MlString × InferT) :=
    List.zipWith (fun p t => (p.1, t)) funs uvars
  have hbind : ∀ p ∈ bindings, checkT 0 (fun k => k ∈ s.domain) p.2 := by
    intro p hp
    obtain ⟨a, b, _, hb, rfl⟩ := existsOfMemZipWith hp
    rw [List.mem_map] at hb
    obtain ⟨n, hn, rfl⟩ := hb
    have hnlt : n < funs.length := by simpa using hn
    rw [checkT_uvar]
    exact hsub (show uvs + n < uvs + funs.length by omega)
  have hres := envRelSoundMerge0 s ienv bindings tenv tenvE ⟨hw, hwalk, hbind, hrel⟩
  have hinf : bindings.map (fun p => (p.1, (0, p.2))) =
      List.zipWith (fun p uvar => (p.1, (0, uvar))) funs
        ((List.range funs.length).map (fun n => InferT.uvar (uvs + n))) := by
    simp only [bindings, uvars, List.map_zipWith]
  have hdecl : convertEnv s bindings =
      List.zipWith (fun p t => (p.1, t)) funs
        ((List.range funs.length).map
          (fun n => convertT (tWalkstar s (InferT.uvar (uvs + n))))) := by
    simp only [convertEnv, bindings, uvars, List.map_zipWith, List.zipWith_map_right]
  rw [hinf, hdecl] at hres
  exact hres

/-- The canonical map parameter witness for moving an empty substitution to a
well-formed one. -/
theorem holFmapAsFiniteSupportParamWitness_envRelESoundEmptyTo_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitnessSound s key

/-- Original `env_rel_e_sound_empty_to`: a soundness relation at the empty
substitution implies one at any well-formed substitution. The relation uses
tschemeApproxModel whose normalizer is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice; this theorem carries t_wfs s. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "env_rel_e_sound_empty_to"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelESoundEmptyTo (s : HolFiniteMapExact Nat InferT) (ienv : Env)
    (tenv : TypeEnv) (tenvE : TenvValExp)
    (h : tWfs s ∧ ienvOk (fun _ => False) ienv ∧
      envRelSoundModel HolFiniteMapExact.holEmpty ienv tenv tenvE) :
    envRelSoundModel s ienv tenv tenvE := by
  rcases h with ⟨hw, _, hrel⟩
  unfold envRelSoundModel at hrel ⊢
  rcases hrel with ⟨h1, h2, hall⟩
  refine ⟨h1, h2, ?_⟩
  intro x ts hlook
  obtain ⟨tvs', t', hcheck, hvarlook, happrox⟩ := hall x ts hlook
  have hemptySub : HolFiniteMapExact.holEmpty.submap s := by
    intro key value found
    simp [HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty] at found
  refine ⟨tvs', t', hcheck, hvarlook, ?_⟩
  exact tschemeApproxWeakening (numTvs tenvE) (numTvs tenvE)
    HolFiniteMapExact.holEmpty s ts (tvs', unconvertT t')
    ⟨happrox, hw, hemptySub, Nat.le_refl _⟩

end Flapjack.Compiler.Inference.EnvRel
