module

public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.ShiftCancel
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.Walk
public import Flapjack.Compiler.Inference.Unify.Walkstar.Induction

@[expose] public section

/-! Normalization commutes with inference-type de Bruijn shifts. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer Flapjack.Compiler.Inference.Unify

private theorem shiftListMap (n : Nat) (ts : List InferT) :
    inferDeBruijnIncList n ts = ts.map (inferDeBruijnInc n) := by
  induction ts with
  | nil => simp [inferDeBruijnIncList]
  | cons t ts ih => simp [inferDeBruijnIncList, ih]

/-- The substitution parameter survives the canonical finite-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_walkstarInc_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Shifting every substitution value commutes with inference-type normalization. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "walkstar_inc"
  (fmap_as_finite_support_parameters := [s])]
theorem walkstarInc (n : Nat) (s : HolFiniteMapExact Nat InferT) (t : InferT) (h : tWfs s) :
    tWalkstar (s.map2 (fun p => inferDeBruijnInc n p.2)) (inferDeBruijnInc n t) =
      inferDeBruijnInc n (tWalkstar s t) := by
  induction t using tWalkstarInd s h with
  | _ t ih =>
    rw [walkstarEqn _ (incWfs n s h), walkstarEqn s h t, walkInc s n t h]
    cases found : tWalk s t with
    | uvar v => simp [inferDeBruijnInc]
    | varDb v => simp [inferDeBruijnInc]
    | app ts tc =>
      simp only [inferDeBruijnInc, shiftListMap, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih ts tc a ⟨found, ha⟩

/-- The substitution parameter survives the canonical finite-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_walkstarInc2_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- The variable case of normalization/shift commutation. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "walkstar_inc2"
  (fmap_as_finite_support_parameters := [s])]
theorem walkstarInc2 (n : Nat) (s : HolFiniteMapExact Nat InferT) (v : Nat) (h : tWfs s) :
    tWalkstar (s.map2 (fun p => inferDeBruijnInc n p.2)) (.uvar v) =
      inferDeBruijnInc n (tWalkstar s (.uvar v)) := by
  simpa [inferDeBruijnInc] using walkstarInc n s (.uvar v) h
/-- The substitution parameter survives the canonical finite-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_checkTSubst_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `check_t_subst` (`inferPropsScript.sml:1167`): a type that passes
    `check_t tvs {}` is already normal for the shifted substitution, so
    normalization leaves it unchanged. HOL's unused `tvs'` set binder is
    retained. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_t_subst"
  (fmap_as_finite_support_parameters := [s])]
theorem checkTSubst (tvs : Nat) (_tvs' : Nat → Prop) (t : InferT)
    (s : HolFiniteMapExact Nat InferT) :
    (h : tWfs s ∧ checkT tvs (fun _ => False) t) →
      t = tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t := by
  intro h
  obtain ⟨hws, hc⟩ := h
  have hinc : tWfs (s.map2 (fun p => inferDeBruijnInc tvs p.2)) := incWfs tvs s hws
  revert hc
  refine InferT.rec
    (motive_1 := fun t => checkT tvs (fun _ => False) t →
      t = tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t)
    (motive_2 := fun ts => checkTList tvs (fun _ => False) ts →
      ts = ts.map (tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2))))
    ?_ ?_ ?_ ?_ ?_ t
  · intro n hc
    rw [(tWalkstarEqn1 (s.map2 (fun p => inferDeBruijnInc tvs p.2)) n [] 0 hinc).1]
  · intro ts tc ih hc
    rw [checkT_app] at hc
    rw [(tWalkstarEqn1 (s.map2 (fun p => inferDeBruijnInc tvs p.2)) 0 ts tc hinc).2]
    congr 1
    exact ih hc
  · intro v hc
    rw [checkT_uvar] at hc
    exact hc.elim
  · intro hc
    rfl
  · intro head tail hh ht hc
    rw [checkTList_cons] at hc
    rw [List.map_cons, ← hh hc.1, ← ht hc.2]

/-- The substitution parameter survives the canonical finite-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarDeBruijnSubst_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `t_walkstar_db_subst` (`inferPropsScript.sml:3336`): normalization
    commutes with inference-type de Bruijn substitution.

    Q27: this proof is about 6x HOL's 8 lines. HOL's `infer_t_ind` has to be
    replayed through the nested-inductive recursor `InferT.rec`, whose second
    motive carries the simultaneous induction over the argument list. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_db_subst"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarDeBruijnSubst (inst : List InferT) (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (h : tWfs s) :
    tWalkstar s (inferDeBruijnSubst inst t) =
      inferDeBruijnSubst (inst.map (tWalkstar s))
        (tWalkstar (s.map2 (fun p => inferDeBruijnInc inst.length p.2)) t) := by
  have hinc : tWfs (s.map2 (fun p => inferDeBruijnInc inst.length p.2)) :=
    incWfs inst.length s h
  refine InferT.rec
    (motive_1 := fun t =>
      tWalkstar s (inferDeBruijnSubst inst t) =
        inferDeBruijnSubst (inst.map (tWalkstar s))
          (tWalkstar (s.map2 (fun p => inferDeBruijnInc inst.length p.2)) t))
    (motive_2 := fun ts => ∀ a ∈ ts,
      tWalkstar s (inferDeBruijnSubst inst a) =
        inferDeBruijnSubst (inst.map (tWalkstar s))
          (tWalkstar (s.map2 (fun p => inferDeBruijnInc inst.length p.2)) a))
    ?_ ?_ ?_ ?_ ?_ t
  · intro n
    rw [(inferDeBruijnSubstAlt inst n [] 0).1]
    rw [(tWalkstarEqn1 (s.map2 (fun p => inferDeBruijnInc inst.length p.2)) n [] 0
      hinc).1]
    rw [(inferDeBruijnSubstAlt (inst.map (tWalkstar s)) n [] 0).1]
    by_cases hn : n < inst.length
    · simp [List.length_map, hn, List.getElem_map]
    · simp [List.length_map, hn, (tWalkstarEqn1 s (n - inst.length) [] 0 h).1]
  · intro ts tc ih
    rw [(inferDeBruijnSubstAlt inst 0 ts tc).2.1]
    rw [(tWalkstarEqn1 s 0 (ts.map (inferDeBruijnSubst inst)) tc h).2]
    rw [(tWalkstarEqn1 (s.map2 (fun p => inferDeBruijnInc inst.length p.2)) 0 ts tc
      hinc).2]
    rw [(inferDeBruijnSubstAlt (inst.map (tWalkstar s)) 0
      (ts.map (tWalkstar (s.map2 (fun p => inferDeBruijnInc inst.length p.2)))) tc).2.1]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha
  · intro v
    rw [(inferDeBruijnSubstAlt inst v [] 0).2.2]
    rw [walkstarInc2 inst.length s v h]
    have hid := dbSubstIncId (inst.map (tWalkstar s)) (tWalkstar s (.uvar v))
    rw [List.length_map] at hid
    exact hid.symm
  · intro a ha
    simp at ha
  · intro head tail hh ht a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hh
    · exact ht a ha

end Flapjack.Compiler.Inference.InferProps
