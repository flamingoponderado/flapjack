module

public import Flapjack.Compiler.Inference.Infer.Generalise
public import Flapjack.Compiler.Inference.InferProps.Substitution
public import Flapjack.Compiler.Inference.InferProps.Substitution.Empty

@[expose] public section

/-! The substitution invariant of the source-shaped finite-map generalizer:
each of HOL's five conjuncts of `generalise_subst`, over the canonical
finite-map carrier. -/
namespace Flapjack.Compiler.Inference.InferProps.Generalise
open Flapjack.Compiler.Inference.Infer.Generalise
open Flapjack.Compiler.Inference.Infer.Substitution
open Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification
open Flapjack.HolFiniteMapExact

/-- The domain of HOL's empty finite map is empty. -/
private theorem emptyDomain {α β : Type} :
    (HolFiniteMapExact.empty : HolFiniteMapExact α β).domain = ∅ := by
  ext key
  simp [HolFiniteMapExact.domain, HolFiniteMapExact.empty]

/-- A HOL-equality update at an absent key keeps the map a submap of its result. -/
private theorem submap_updateEq (s : HolFiniteMapExact Nat Nat) (k v : Nat)
    (h : s.lookup k = none) : s.submap (s.updateEq (k, v)) := by
  intro key value hk
  by_cases hk' : key = k
  · rw [hk'] at hk
    rw [h] at hk
    exact absurd hk (by simp)
  · simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ite_eq_right hk']
    exact hk

/-- The domain of a single update is the old domain plus the updated key. -/
private theorem domain_updateEq (s : HolFiniteMapExact Nat Nat) (k v : Nat) :
    (s.updateEq (k, v)).domain = insert k s.domain := by
  ext key
  simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, HolFiniteMapExact.domain,
    Set.mem_insert_iff]
  by_cases h : key = k
  · simp [h]
  · simp [h]

/-- The lookup of a single update at the updated key. -/
private theorem lookup_updateEq (s : HolFiniteMapExact Nat Nat) (k v : Nat) :
    (s.updateEq (k, v)).lookup k = some v := by
  simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL]
  simp

/-- A `varDb` type has no inference variables. -/
private theorem notTVarsVarDb (k v : Nat) : ¬ tVars (.varDb k) v := by
  simp [tVars, encodeInferT, vars]

/-- A `uvar` type has exactly that inference variable. -/
private theorem tVarsUvar (k v : Nat) : tVars (.uvar k) v ↔ v = k := by
  simp [tVars, encodeInferT, vars]

/-- The set of generalized variables of a `varDb` type is empty. -/
private theorem setOfVarDb (k m : Nat) :
    {v | tVars (.varDb k) v ∧ m ≤ v} = (∅ : Set Nat) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  exact iff_false_intro (fun h => (notTVarsVarDb k v) h.1)

/-- The set of generalized variables of a `uvar` type below a reached minimum. -/
private theorem setOfUvarHit (k m : Nat) (hm : m ≤ k) :
    {v | tVars (.uvar k) v ∧ m ≤ v} = ({k} : Set Nat) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, -⟩
    exact (tVarsUvar k v).mp hv
  · intro hvk
    rw [hvk]
    exact ⟨(tVarsUvar k k).mpr rfl, hm⟩

/-- The set of generalized variables of an unreached `uvar` type is empty. -/
private theorem setOfUvarMiss (k m : Nat) (hm : ¬ m ≤ k) :
    {v | tVars (.uvar k) v ∧ m ≤ v} = (∅ : Set Nat) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  refine iff_false_intro (fun h => ?_)
  have hvk := (tVarsUvar k v).mp h.1
  rw [hvk] at h
  exact hm h.2

mutual
/-- The type conjunct of `generalise_subst`: the five invariants after one
    generalization step. -/
private theorem generaliseSubstType (t : InferT) :
    ∀ (m n : Nat) (s : HolFiniteMapExact Nat Nat) (tvs : Nat)
      (s' : HolFiniteMapExact Nat Nat) (t' : InferT),
      generaliseMap m n s t = (tvs, s', t') →
        s.submap s' ∧
          s'.domain = s.domain ∪ {v | tVars t v ∧ m ≤ v} ∧
          (∀ v, v ∈ s'.domain \ s.domain →
            ∃ tv, s'.lookup v = some tv ∧ n ≤ tv ∧ tv < tvs + n) ∧
          (∀ v, tVars t' v → v < m) ∧
          inferSubst s' t = inferSubst s t' := by
  intro m n s tvs s' t' h
  cases t with
  | varDb k =>
    simp only [generaliseMap, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨submap_refl s, ?_, ?_, ?_, rfl⟩
    · rw [setOfVarDb, Set.union_empty]
    · intro v hv
      exact absurd hv.1 hv.2
    · intro v hv
      exact absurd hv (notTVarsVarDb k v)
  | uvar k =>
    cases hlk : s.lookup k with
    | none =>
      by_cases hm : m ≤ k
      · simp only [generaliseMap, hlk, hm] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨submap_updateEq s k n hlk, ?_, ?_, ?_, ?_⟩
        · rw [domain_updateEq, setOfUvarHit k m hm, Set.insert_eq, Set.union_comm]
        · intro v hv
          rw [domain_updateEq] at hv
          have hvk : v = k := by
            rcases hv.1 with hk | hin
            · exact hk
            · exact absurd hin hv.2
          rw [hvk]
          exact ⟨n, lookup_updateEq s k n, by omega, by omega⟩
        · intro v hv
          exact absurd hv (notTVarsVarDb n v)
        · simp only [inferSubst]
          rw [lookup_updateEq]
      · simp only [generaliseMap, hlk, hm] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨submap_refl s, ?_, ?_, ?_, rfl⟩
        · rw [setOfUvarMiss k m hm, Set.union_empty]
        · intro v hv
          exact absurd hv.1 hv.2
        · intro v hv
          have hvk := (tVarsUvar k v).mp hv
          rw [hvk]
          exact Nat.lt_of_not_le hm
    | some value =>
      simp only [generaliseMap, hlk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hkdom : k ∈ s.domain := by
        show s.lookup k ≠ none
        rw [hlk]
        simp
      have hsub : {v | tVars (.uvar k) v ∧ m ≤ v} ⊆ s.domain := by
        intro v hv
        have hvk := (tVarsUvar k v).mp hv.1
        rw [hvk]
        exact hkdom
      refine ⟨submap_refl s, ?_, ?_, ?_, ?_⟩
      · rw [Set.union_eq_left.mpr hsub]
      · intro v hv
        exact absurd hv.1 hv.2
      · intro v hv
        exact absurd hv (notTVarsVarDb value v)
      · simp only [inferSubst, hlk]
  | app ts name =>
    simp only [generaliseMap] at h
    cases inner : generaliseListMap m n s ts with
    | mk count rest =>
      cases rest with
      | mk subst types =>
        simp only [inner, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hsub, hdom, hnew, hbound, hsubst⟩ :=
          generaliseSubstList ts m n s count subst types inner
        refine ⟨hsub, ?_, hnew, ?_, ?_⟩
        · have hset : {v | tVars (.app ts name) v ∧ m ≤ v} =
              {v | (∃ t ∈ ts, tVars t v) ∧ m ≤ v} := by
            ext v
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hv, hm⟩
              have hmv : v ∈ Set.ofPred (tVars (.app ts name)) := hv
              rw [tVarsEqn.2.1] at hmv
              simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq] at hmv
              obtain ⟨_, ⟨t, ht, rfl⟩, htv⟩ := hmv
              exact ⟨⟨t, ht, htv⟩, hm⟩
            · rintro ⟨⟨t, ht, htv⟩, hm⟩
              refine ⟨?_, hm⟩
              change v ∈ Set.ofPred (tVars (.app ts name))
              rw [tVarsEqn.2.1]
              exact Set.mem_sUnion.mpr ⟨Set.ofPred (tVars t),
                Set.mem_image_of_mem (fun t => Set.ofPred (tVars t)) (by simpa using ht), htv⟩
          rw [hdom, hset]
        · intro v hv
          have hmv : v ∈ Set.ofPred (tVars (.app types name)) := hv
          rw [tVarsEqn.2.1 types name] at hmv
          simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq] at hmv
          obtain ⟨_, ⟨t, ht, rfl⟩, htv⟩ := hmv
          exact hbound v ⟨t, ht, htv⟩
        · simp only [inferSubst]
          rw [hsubst]
termination_by sizeOf t

/-- The list conjunct of `generalise_subst`. -/
private theorem generaliseSubstList (ts : List InferT) :
    ∀ (m n : Nat) (s : HolFiniteMapExact Nat Nat) (tvs : Nat)
      (s' : HolFiniteMapExact Nat Nat) (ts' : List InferT),
      generaliseListMap m n s ts = (tvs, s', ts') →
        s.submap s' ∧
          s'.domain = s.domain ∪ {v | (∃ t ∈ ts, tVars t v) ∧ m ≤ v} ∧
          (∀ v, v ∈ s'.domain \ s.domain →
            ∃ tv, s'.lookup v = some tv ∧ n ≤ tv ∧ tv < tvs + n) ∧
          (∀ v, (∃ t ∈ ts', tVars t v) → v < m) ∧
          ts.map (inferSubst s') = ts'.map (inferSubst s) := by
  intro m n s tvs s' ts' h
  cases ts with
  | nil =>
    simp only [generaliseListMap, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hset : {v | (∃ t ∈ ([] : List InferT), tVars t v) ∧ m ≤ v} = (∅ : Set Nat) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      exact iff_false_intro (fun h => by simp at h)
    refine ⟨submap_refl s, ?_, ?_, ?_, rfl⟩
    · rw [hset, Set.union_empty]
    · intro v hv
      exact absurd hv.1 hv.2
    · intro v hv
      simp at hv
  | cons t rest =>
    simp only [generaliseListMap] at h
    cases head : generaliseMap m n s t with
    | mk count rest1 =>
      cases rest1 with
      | mk mid headType =>
        simp only [head] at h
        cases tail : generaliseListMap m (count + n) mid rest with
        | mk count' rest2 =>
          cases rest2 with
          | mk final tailTypes =>
            simp only [tail, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hsub1, hdom1, hnew1, hbound1, hsubst1⟩ :=
              generaliseSubstType t m n s count mid headType head
            obtain ⟨hsub2, hdom2, hnew2, hbound2, hsubst2⟩ :=
              generaliseSubstList rest m (count + n) mid count' final tailTypes tail
            have hnewMid : ∀ v, v ∈ mid.domain \ s.domain → m ≤ v := by
              intro v hv
              rw [hdom1] at hv
              rcases hv.1 with hin | hin
              · exact absurd hin hv.2
              · exact hin.2
            have hnewFinal : ∀ v, v ∈ final.domain \ mid.domain → m ≤ v := by
              intro v hv
              rw [hdom2] at hv
              rcases hv.1 with hin | hin
              · exact absurd hin hv.2
              · exact hin.2
            have hset : {v | (∃ u ∈ t :: rest, tVars u v) ∧ m ≤ v} =
                {v | tVars t v ∧ m ≤ v} ∪
                  {v | (∃ u ∈ rest, tVars u v) ∧ m ≤ v} := by
              ext v
              simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_cons,
                exists_eq_or_imp]
              tauto
            refine ⟨submap_trans hsub1 hsub2, ?_, ?_, ?_, ?_⟩
            · rw [hdom2, hdom1, hset, Set.union_assoc]
            · intro v hv
              by_cases hin : v ∈ mid.domain
              · obtain ⟨tv, hlk, hlo, hhi⟩ := hnew1 v ⟨hin, hv.2⟩
                exact ⟨tv, hsub2 v tv hlk, hlo, by omega⟩
              · obtain ⟨tv, hlk, hlo, hhi⟩ := hnew2 v ⟨hv.1, hin⟩
                exact ⟨tv, hlk, by omega, by omega⟩
            · intro v hv
              obtain ⟨u, hu, huv⟩ := hv
              rcases List.mem_cons.mp hu with rfl | hu
              · exact hbound1 v huv
              · exact hbound2 v ⟨u, hu, huv⟩
            · simp only [List.map_cons]
              have hhead : inferSubst final t = inferSubst s headType := by
                have h1 :=
                  (Flapjack.Compiler.Inference.InferProps.Substitution.inferSubstSubmap.1
                    t mid final m ⟨hsub2, ?_, hnewFinal⟩).symm
                · exact h1.trans hsubst1
                · intro v hv
                  rw [hdom1]
                  exact Or.inr hv
              have htail : tailTypes.map (inferSubst mid) = tailTypes.map (inferSubst s) := by
                refine (Flapjack.Compiler.Inference.InferProps.Substitution.inferSubstSubmap.2
                  tailTypes s mid m ⟨hsub1, ?_, hnewMid⟩).symm
                intro v hv
                obtain ⟨u, huv, hu, hm⟩ := hv
                obtain ⟨t, ht, hfl⟩ := List.mem_map.mp hu
                rw [← hfl] at huv
                have hlt := hbound2 v ⟨t, ht, huv⟩
                exact absurd hm (by omega)
              rw [hhead, hsubst2, htail]
termination_by sizeOf ts
end

/-- Original `generalise_subst` (`inferPropsScript.sml:208`): the generalization
    substitution extends the input map, records exactly the generalized
    variables, gives fresh variables to the new bindings, keeps the generalized
    type's variables below the minimum, and commutes with substitution. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_subst"]
theorem generaliseSubst :
    (∀ (t : InferT) (m n : Nat) (s : HolFiniteMapExact Nat Nat) (tvs : Nat)
      (s' : HolFiniteMapExact Nat Nat) (t' : InferT),
      generaliseMap m n s t = (tvs, s', t') →
        s.submap s' ∧
          s'.domain = s.domain ∪ {v | tVars t v ∧ m ≤ v} ∧
          (∀ v, v ∈ s'.domain \ s.domain →
            ∃ tv, s'.lookup v = some tv ∧ n ≤ tv ∧ tv < tvs + n) ∧
          (∀ v, tVars t' v → v < m) ∧
          inferSubst s' t = inferSubst s t') ∧
    (∀ (ts : List InferT) (m n : Nat) (s : HolFiniteMapExact Nat Nat) (tvs : Nat)
      (s' : HolFiniteMapExact Nat Nat) (ts' : List InferT),
      generaliseListMap m n s ts = (tvs, s', ts') →
        s.submap s' ∧
          s'.domain = s.domain ∪ {v | (∃ t ∈ ts, tVars t v) ∧ m ≤ v} ∧
          (∀ v, v ∈ s'.domain \ s.domain →
            ∃ tv, s'.lookup v = some tv ∧ n ≤ tv ∧ tv < tvs + n) ∧
          (∀ v, (∃ t ∈ ts', tVars t v) → v < m) ∧
          ts.map (inferSubst s') = ts'.map (inferSubst s)) := by
  constructor
  · intro t m n s tvs s' t' h
    exact generaliseSubstType t m n s tvs s' t' h
  · intro ts m n s tvs s' ts' h
    exact generaliseSubstList ts m n s tvs s' ts' h

/-- Generalizing from the empty substitution: the resulting map is defined
 exactly on the input type variables, every image is a fresh variable above
 `n`, the output types have no type variables left, and the output list is the
 input list substituted by the resulting map. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_subst_empty"]
theorem generaliseSubstEmpty :
    ∀ (n : Nat) (ts : List InferT) (tvs : Nat) (s : HolFiniteMapExact Nat Nat)
      (ts' : List InferT),
      generaliseListMap 0 n HolFiniteMapExact.empty ts = (tvs, s, ts') →
        s.domain = {v | ∃ t ∈ ts, tVars t v} ∧
        (∀ uv, uv ∈ s.domain → ∃ tv, s.lookup uv = some tv ∧ tv < tvs + n) ∧
        {v | ∃ t ∈ ts', tVars t v} = (∅ : Set Nat) ∧
        ts' = ts.map (inferSubst s) := by
  intro n ts tvs s ts' h
  obtain ⟨_, h2, h3, h4, h5⟩ :=
    generaliseSubst.2 ts 0 n HolFiniteMapExact.empty tvs s ts' h
  have g1 : s.domain = {v | ∃ t ∈ ts, tVars t v} := by
    rw [h2]
    simp only [emptyDomain, Set.empty_union]
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hv
      exact hv.1
    · intro hv
      exact ⟨hv, Nat.zero_le v⟩
  have g2 : ∀ uv, uv ∈ s.domain → ∃ tv, s.lookup uv = some tv ∧ tv < tvs + n := by
    intro uv huv
    have hmem : uv ∈ s.domain \ (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat).domain := by
      simp [huv, emptyDomain]
    obtain ⟨tv, hlk, _, hlt⟩ := h3 uv hmem
    exact ⟨tv, hlk, hlt⟩
  have g3 : {v | ∃ t ∈ ts', tVars t v} = (∅ : Set Nat) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    exact iff_false_intro (fun hv => absurd (h4 v hv) (Nat.not_lt_zero v))
  have g4 : ts' = ts.map (inferSubst s) := by
    have h5' : ts.map (inferSubst s) = ts' := by
      rw [h5]
      simpa [HolFiniteMapExact.holEmpty] using
        (Flapjack.Compiler.Inference.InferProps.Substitution.Empty.inferSubstFempty.2 ts')
    exact h5'.symm
  exact ⟨g1, g2, g3, g4⟩

end Flapjack.Compiler.Inference.InferProps.Generalise
