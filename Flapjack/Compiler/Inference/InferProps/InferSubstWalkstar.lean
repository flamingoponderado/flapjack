module

public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.InferProps.Substitution
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Inference substitution followed by de Bruijn substitution. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Infer.Substitution
open Flapjack.Compiler.Inference.Unify

local instance : Nonempty InferT := ⟨.uvar 0⟩

/-- A list whose members all pass `checkT` contributes each of its members. -/
private theorem checkTListMem (n : Nat) (uvars : Nat → Prop) (t : InferT) (ts : List InferT) :
    checkTList n uvars ts → t ∈ ts → checkT n uvars t := by
  induction ts with
  | nil =>
    intro _ ht
    simp at ht
  | cons a as ih =>
    intro hcheck ht
    rw [checkTList_cons] at hcheck
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hcheck.1
    · exact ih hcheck.2 ht

/-- A variable of an application's argument is a variable of the application. -/
private theorem memTVarsApp {x : Nat} {a : InferT} {ts : List InferT} (tc : Nat)
    (ha : a ∈ ts) (hx : tVars a x) : tVars (.app ts tc) x := by
  change x ∈ Set.ofPred (tVars (.app ts tc))
  rw [tVarsEqn.2.1]
  exact Set.mem_sUnion.mpr ⟨Set.ofPred (tVars a),
    Set.mem_image_of_mem (fun t => Set.ofPred (tVars t)) (by simpa using ha), hx⟩

/-- The canonical map parameter `b` survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_inferDeBruijnSubstInferSubstWalkstar_b
    (b : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).lookup key = b.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).finiteSupport = b.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b) = b :=
  holFmapAsFiniteSupportParamWitness_inferSubst_subst b key

/-- Original `infer_deBruijn_subst_infer_subst_walkstar`
    (`inferPropsScript.sml:3440`): applying the inference substitution `b` and
    then the de Bruijn list substitution `subst` agrees with normalization,
    provided every value of `b` indexes `subst` and every free variable of the
    term lies in `b`'s domain. HOL's unused `n` binder is polymorphic (`:α`) and
    is retained together with its type variable. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_deBruijn_subst_infer_subst_walkstar"
  (fmap_as_finite_support_parameters := [b])]
theorem inferDeBruijnSubstInferSubstWalkstar
    {α : Type} (b : HolFiniteMapExact Nat Nat) (subst : List InferT) (_n : α) (m : Nat → Prop)
    (s : HolFiniteMapExact Nat InferT)
    (h : (∀ k v, b.lookup k = some v → v < subst.length) ∧ tWfs s) :
    (∀ t : InferT,
      ((∀ x, tVars t x →
          Flapjack.holEl ((b.lookup x).getD 0) subst = tWalkstar s (.uvar x)) ∧
        checkT 0 m t ∧
        (∀ x, tVars t x → x ∈ b.domain)) →
      inferDeBruijnSubst subst (inferSubst b t) = tWalkstar s t) ∧
    (∀ ts : List InferT,
      ((∀ a ∈ ts, ∀ x, tVars a x →
          Flapjack.holEl ((b.lookup x).getD 0) subst = tWalkstar s (.uvar x)) ∧
        (∀ a ∈ ts, checkT 0 m a) ∧
        (∀ a ∈ ts, ∀ x, tVars a x → x ∈ b.domain)) →
      ts.map (fun a => inferDeBruijnSubst subst (inferSubst b a)) = ts.map (tWalkstar s)) := by
  obtain ⟨hrange, hwfs⟩ := h
  have typeAll : ∀ t : InferT,
      ((∀ x, tVars t x →
          Flapjack.holEl ((b.lookup x).getD 0) subst = tWalkstar s (.uvar x)) ∧
        checkT 0 m t ∧
        (∀ x, tVars t x → x ∈ b.domain)) →
      inferDeBruijnSubst subst (inferSubst b t) = tWalkstar s t := by
    intro t
    refine InferT.rec
      (motive_1 := fun t =>
        ((∀ x, tVars t x →
            Flapjack.holEl ((b.lookup x).getD 0) subst = tWalkstar s (.uvar x)) ∧
          checkT 0 m t ∧
          (∀ x, tVars t x → x ∈ b.domain)) →
        inferDeBruijnSubst subst (inferSubst b t) = tWalkstar s t)
      (motive_2 := fun ts => ∀ a ∈ ts,
        ((∀ x, tVars a x →
            Flapjack.holEl ((b.lookup x).getD 0) subst = tWalkstar s (.uvar x)) ∧
          checkT 0 m a ∧
          (∀ x, tVars a x → x ∈ b.domain)) →
        inferDeBruijnSubst subst (inferSubst b a) = tWalkstar s a)
      ?_ ?_ ?_ ?_ ?_ t
    · intro k hprem
      obtain ⟨hvar, hcheck, hdom⟩ := hprem
      simp only [checkT_varDb] at hcheck
      omega
    · intro ts tc ih hprem
      obtain ⟨hvar, hcheck, hdom⟩ := hprem
      simp only [inferSubst]
      rw [(inferDeBruijnSubstAlt subst 0 (ts.map (inferSubst b)) tc).2.1]
      rw [(tWalkstarEqn1 s 0 ts tc hwfs).2]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha ⟨fun x hx => hvar x (memTVarsApp tc ha hx),
        checkTListMem 0 m a ts (by simpa using hcheck) ha,
        fun x hx => hdom x (memTVarsApp tc ha hx)⟩
    · intro v hprem
      obtain ⟨hvar, hcheck, hdom⟩ := hprem
      have hvars : v ∈ Set.ofPred (tVars (.uvar v)) := by
        rw [tVarsEqn.2.2]
        exact Set.mem_singleton v
      cases hlook : b.lookup v with
      | none =>
        have hdomv : v ∈ b.domain := hdom v hvars
        simp [HolFiniteMapExact.domain] at hdomv
        exact absurd hlook hdomv
      | some w =>
        have hw : w < subst.length := hrange v w hlook
        have hprem : Flapjack.holEl w subst = tWalkstar s (.uvar v) := by
          simpa [hlook] using hvar v hvars
        simp only [inferSubst, hlook]
        rw [(inferDeBruijnSubstAlt subst w [] 0).1]
        rw [dite_eq_left hw]
        rw [← holEl_eq_getElem w subst hw]
        exact hprem
    · intro a ha
      simp at ha
    · intro head tail hh ht a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hh
      · exact ht a ha
  constructor
  · exact typeAll
  · intro ts
    induction ts with
    | nil =>
      intro _
      simp
    | cons a as ih =>
      intro hprem
      obtain ⟨hvar, hcheck, hdom⟩ := hprem
      rw [List.map_cons, List.map_cons]
      congr 1
      · exact typeAll a ⟨fun x hx => hvar a (by simp) x hx, hcheck a (by simp),
          fun x hx => hdom a (by simp) x hx⟩
      · exact ih ⟨fun b' hb => hvar b' (by simp [hb]),
          fun b' hb => hcheck b' (by simp [hb]),
          fun b' hb => hdom b' (by simp [hb])⟩

end Flapjack.Compiler.Inference.InferProps
