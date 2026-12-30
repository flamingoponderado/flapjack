module

public import Flapjack.Compiler.Inference.EnvRel
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.Walkstar
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.WellFounded
public import Flapjack.TypeSysProps.DbSubst
public import Flapjack.TypeSysProps.Freevars
public import Flapjack.Compiler.Inference.Unify.Walkstar

@[expose] public section

/-! Substitution and conversion after inference normalization. -/
namespace Flapjack.Compiler.Inference.EnvRel
open Flapjack.TypeSystemHOL Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.Infer Flapjack.Compiler.Inference.InferProps

mutual
/-- Structural induction for substitution after inference normalization. -/
private theorem dbSubstInferSubstSwapType (t : SemanticT) (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) (subst : List InferT)
    (hw : tWfs s) (h : checkFreevars tvs [] t = true) :
    convertT (tWalkstar s (Infer.inferDeBruijnSubst subst (unconvertT t))) =
      deBruijnSubst 0 (subst.map (convertT ∘ tWalkstar s)) t := by
  cases t with
  | var name => simp [checkFreevars] at h
  | varDb k =>
    by_cases hk : k < subst.length
    · simp [unconvertT, Infer.inferDeBruijnSubst, deBruijnSubst, hk]
    · simp [unconvertT, Infer.inferDeBruijnSubst, deBruijnSubst, hk,
        (tWalkstarEqn1 s (k - subst.length) [] 0 hw).1, convertT]
  | app ts tc =>
    have hl : checkFreevarsList tvs [] ts = true := by simpa [checkFreevars] using h
    simp [unconvertT, Infer.inferDeBruijnSubst, deBruijnSubst,
      (tWalkstarEqn1 s 0 _ tc hw).2, convertTEqn.2,
      dbSubstInferSubstSwapList ts tvs s subst hw hl]
termination_by sizeOf t

/-- List recursion for substitution after inference normalization. -/
private theorem dbSubstInferSubstSwapList (ts : List SemanticT) (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) (subst : List InferT)
    (hw : tWfs s) (h : checkFreevarsList tvs [] ts = true) :
    (Infer.inferDeBruijnSubstList subst (unconvertTList ts)).map (convertT ∘ tWalkstar s) =
      deBruijnSubstList 0 (subst.map (convertT ∘ tWalkstar s)) ts := by
  cases ts with
  | nil => simp [unconvertTList, Infer.inferDeBruijnSubstList, deBruijnSubstList]
  | cons t ts =>
    simp only [checkFreevarsList, Bool.and_eq_true] at h
    simp [unconvertTList, Infer.inferDeBruijnSubstList, deBruijnSubstList,
      dbSubstInferSubstSwapType t tvs s subst hw h.1,
      dbSubstInferSubstSwapList ts tvs s subst hw h.2]
termination_by sizeOf ts
end

/-- The inference substitution survives the canonical finite-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_dbSubstInferSubstSwap3_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad
        (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad
        (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad
        (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "db_subst_infer_subst_swap3"
  (fmap_as_finite_support_parameters := [s])]
theorem dbSubstInferSubstSwap3 (t : SemanticT) (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) (subst : List InferT)
    (h : tWfs s ∧ checkFreevars tvs [] t = true) :
    convertT (tWalkstar s (Infer.inferDeBruijnSubst subst (unconvertT t))) =
      deBruijnSubst 0 (subst.map (convertT ∘ tWalkstar s)) t :=
  dbSubstInferSubstSwapType t tvs s subst h.1 h.2

private theorem checkTListForallEnv {n : Nat} {uvars : Nat → Prop} {ts : List InferT} :
    checkTList n uvars ts ↔ ∀ t ∈ ts, checkT n uvars t := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [checkTList_cons, List.mem_cons, forall_eq_or_imp, ih]

mutual
private theorem dbSubstInferSubstSwapEnvType (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (tvs uvar n : Nat)
    (hw : tWfs s) (hdom : {k : Nat | k < uvar + tvs} ⊆ s.domain)
    (huv : ∀ uv, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv)))
    (hcheck : checkT tvs (fun v => v ∈ s.domain) t) :
    convertT (tWalkstar s
        (inferDeBruijnSubst
          ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) t)) =
      deBruijnSubst 0
        (((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
          (fun x => convertT (tWalkstar s x)))
        (convertT (tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t)) := by
  have hwShift : tWfs (s.map2 (fun p => inferDeBruijnInc tvs p.2)) := incWfs tvs s hw
  cases t with
  | uvar v =>
    have hv : v ∈ s.domain := by simpa using hcheck
    have hshift : tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) (.uvar v) =
        inferDeBruijnInc tvs (tWalkstar s (.uvar v)) :=
      walkstarInc2 tvs s v hw
    rw [(inferDeBruijnSubstAlt
      ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) v [] 0).2.2]
    rw [hshift]
    have hconv : convertT (inferDeBruijnInc tvs (tWalkstar s (.uvar v))) =
        deBruijnInc 0 tvs (convertT (tWalkstar s (.uvar v))) :=
      convertInc (tWalkstar s (.uvar v)) tvs n (huv v hv)
    rw [hconv]
    have hlen : ((((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
        (fun x => convertT (tWalkstar s x)))).length = tvs := by
      simp
    have hcancel : deBruijnSubst 0
        (((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
          (fun x => convertT (tWalkstar s x)))
        (deBruijnInc 0 tvs (convertT (tWalkstar s (.uvar v)))) =
          convertT (tWalkstar s (.uvar v)) := by
      have h := Flapjack.TypeSysProps.subst_inc_cancel.1
        (convertT (tWalkstar s (.uvar v)))
        (((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
          (fun x => convertT (tWalkstar s x))) 0
      rw [Nat.zero_add, hlen] at h
      rw [Flapjack.TypeSysProps.deBruijnInc_zero.1] at h
      exact h
    rw [hcancel]
  | varDb k =>
    have hk : k < tvs := by simpa using hcheck
    have hklen : k < ((List.range tvs).map (fun i => InferT.uvar (uvar + i))).length := by
      simpa using hk
    have hinfer : inferDeBruijnSubst
        ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) (.varDb k)
        = .uvar (uvar + k) := by
      rw [(inferDeBruijnSubstAlt
        ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) k [] 0).1]
      simp only [dite_eq_left hklen, List.getElem_map,
        List.getElem_range (by simpa using hk)]
    rw [hinfer, (tWalkstarEqn1 (s.map2 (fun p => inferDeBruijnInc tvs p.2))
      k [] 0 hwShift).1, convertTEqn.1]
    have hcond : 0 ≤ k ∧ k < (((List.range tvs).map
        (fun i => InferT.uvar (uvar + i))).map
        (fun x => convertT (tWalkstar s x))).length + 0 := by
      refine ⟨Nat.zero_le k, ?_⟩
      simp only [List.length_map, List.length_range, Nat.add_zero]
      exact hk
    simp only [deBruijnSubst, dite_eq_left hcond, Nat.sub_zero]
    rw [List.getElem_map, List.getElem_map, List.getElem_range (by simpa using hk)]
  | app ts tc =>
    have hlist : checkTList tvs (fun v => v ∈ s.domain) ts := by
      simpa [checkT] using hcheck
    have hforall : ∀ t ∈ ts, checkT tvs (fun v => v ∈ s.domain) t :=
      checkTListForallEnv.mp hlist
    have hrec := dbSubstInferSubstSwapEnvList ts s tvs uvar n hw hdom huv hforall
    have hstep1 := (inferDeBruijnSubstAlt
      ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) 0 ts tc).2.1
    have hwalkL := (tWalkstarEqn1 s 0
      (ts.map (inferDeBruijnSubst
        ((List.range tvs).map (fun i => InferT.uvar (uvar + i))))) tc hw).2
    have hwalkR := (tWalkstarEqn1 (s.map2 (fun p => inferDeBruijnInc tvs p.2))
      0 ts tc hwShift).2
    rw [hstep1, hwalkL, convertTEqn.2, hwalkR, convertTEqn.2]
    simp only [deBruijnSubst, Flapjack.TypeSysProps.deBruijnSubstList_eq_map]
    simp only [List.map_map, Function.comp_def] at hrec ⊢
    rw [hrec]
termination_by sizeOf t

private theorem dbSubstInferSubstSwapEnvList (ts : List InferT)
    (s : HolFiniteMapExact Nat InferT) (tvs uvar n : Nat)
    (hw : tWfs s) (hdom : {k : Nat | k < uvar + tvs} ⊆ s.domain)
    (huv : ∀ uv, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv)))
    (hcheck : ∀ t ∈ ts, checkT tvs (fun v => v ∈ s.domain) t) :
    ts.map (fun t => convertT (tWalkstar s
        (inferDeBruijnSubst
          ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) t))) =
      ts.map (fun t => deBruijnSubst 0
        (((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
          (fun x => convertT (tWalkstar s x)))
        (convertT (tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t))) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [List.mem_cons, forall_eq_or_imp] at hcheck
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨dbSubstInferSubstSwapEnvType t s tvs uvar n hw hdom huv hcheck.1,
      dbSubstInferSubstSwapEnvList ts s tvs uvar n hw hdom huv hcheck.2⟩
termination_by sizeOf ts
end

/-- The canonical map parameter witness for `db_subst_infer_subst_swap`. -/
theorem holFmapAsFiniteSupportParamWitness_dbSubstInferSubstSwap_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `db_subst_infer_subst_swap`: normalization commutes with the
offset fresh-uvar substitution and conversion for a checked type and list.
HOL's `infer_deBruijn_inc tvs o_f s` is the value-shifted map
`s.map2 (fun p => inferDeBruijnInc tvs p.2)`.  The set `count (uvar + tvs)`
is `{k | k < uvar + tvs}` and `FDOM s` is `s.domain`.  The walkstar model is
equal to HOL's definition for well-formed substitutions only.  Outside t_wfs
HOL leaves t_walkstar unspecified and Lean makes a choice.  The theorem
carries the t_wfs s premise.
Length note: HOL is 51 lines from the Theorem line through QED (76-126).
Lean is 34 lines plus 113 lines of private helpers, 147 including helpers
(about 2.9x). -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "db_subst_infer_subst_swap"
  (fmap_as_finite_support_parameters := [s])]
theorem dbSubstInferSubstSwap :
    (∀ (t : InferT) (s : HolFiniteMapExact Nat InferT)
      (tvs uvar n : Nat),
      tWfs s ∧ {k : Nat | k < uvar + tvs} ⊆ s.domain ∧
        (∀ uv, uv ∈ s.domain →
          checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
        checkT tvs (fun v => v ∈ s.domain) t →
      convertT (tWalkstar s
          (inferDeBruijnSubst
            ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) t)) =
        deBruijnSubst 0
          (((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
            (fun x => convertT (tWalkstar s x)))
          (convertT (tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t))) ∧
    ∀ (ts : List InferT) (s : HolFiniteMapExact Nat InferT)
      (tvs uvar n : Nat),
      tWfs s ∧ {k : Nat | k < uvar + tvs} ⊆ s.domain ∧
        (∀ uv, uv ∈ s.domain →
          checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
        (∀ t ∈ ts, checkT tvs (fun v => v ∈ s.domain) t) →
      ts.map (fun t => convertT (tWalkstar s
          (inferDeBruijnSubst
            ((List.range tvs).map (fun i => InferT.uvar (uvar + i))) t))) =
        ts.map (fun t => deBruijnSubst 0
          (((List.range tvs).map (fun i => InferT.uvar (uvar + i))).map
            (fun x => convertT (tWalkstar s x)))
          (convertT (tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t))) := by
  constructor
  · intro t s tvs uvar n h
    rcases h with ⟨hw, hdom, huv, hcheck⟩
    exact dbSubstInferSubstSwapEnvType t s tvs uvar n hw hdom huv hcheck
  · intro ts s tvs uvar n h
    rcases h with ⟨hw, hdom, huv, hcheck⟩
    exact dbSubstInferSubstSwapEnvList ts s tvs uvar n hw hdom huv hcheck

end Flapjack.Compiler.Inference.EnvRel
