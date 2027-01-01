module

public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Unify.EncodingInvariant
public import Flapjack.Compiler.Inference.Unify.ListUnification
public import Flapjack.Compiler.Inference.Unify.Unification.Soundness

@[expose] public section

/-! The checked-type preservation lemmas for unification and constraint lists. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Infer.Completion
open Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification

/-- The checked-type predicate transported to the first-order encoding of an
inference type or an inference-type list. -/
private def checkTerm (tvs : Nat) (uvs : Nat → Prop) : Term Atom → Prop
  | .var n => uvs n
  | .pair a b => checkTerm tvs uvs a ∧ checkTerm tvs uvs b
  | .const (.dbTag n) => n < tvs
  | .const _ => True

mutual
/-- The encoded checked-type predicate agrees with `checkT` on types. -/
private theorem checkTerm_encodeType (tvs : Nat) (uvs : Nat → Prop) (t : InferT) :
    checkTerm tvs uvs (encodeInferT t) ↔ checkT tvs uvs t := by
  cases t with
  | varDb n => simp [encodeInferT, checkTerm]
  | uvar n => simp [encodeInferT, checkTerm]
  | app ts tc =>
    have hlist := checkTerm_encodeList tvs uvs ts
    simp [encodeInferT, checkTerm, hlist]
termination_by sizeOf t

/-- The encoded checked-type predicate agrees with `checkTList` on lists. -/
private theorem checkTerm_encodeList (tvs : Nat) (uvs : Nat → Prop)
    (ts : List InferT) :
    checkTerm tvs uvs (encodeInferTs ts) ↔ checkTList tvs uvs ts := by
  cases ts with
  | nil => simp [encodeInferTs, checkTerm]
  | cons t ts =>
    have hhead := checkTerm_encodeType tvs uvs t
    have htail := checkTerm_encodeList tvs uvs ts
    simp [encodeInferTs, checkTerm, hhead, htail]
termination_by sizeOf ts
end

/-- `checkS` transported to an encoded first-order substitution. -/
private def checkSubst (tvs : Nat) (uvs : Nat → Prop)
    (s : HolFiniteMapExact Nat (Term Atom)) : Prop :=
  ∀ k t, s.lookup k = some t → checkTerm tvs uvs t

/-- The encoded checked-type substitution agrees with `checkS`. -/
private theorem checkSubst_encodeSubst (tvs : Nat) (uvs : Nat → Prop)
    (s : HolFiniteMapExact Nat InferT) :
    checkSubst tvs uvs (encodeSubst s) ↔ checkS tvs uvs s := by
  constructor
  · intro h uv hdom
    cases hl : s.lookup uv with
    | none =>
      have hne : s.lookup uv ≠ none := hdom
      simp [hl] at hne
    | some t =>
      have h' := h uv (encodeInferT t) (by
        simp only [encodeSubst, HolFiniteMapExact.lookup_map2, hl, Option.map_some])
      rw [checkTerm_encodeType] at h'
      simpa [hl] using h'
  · intro h k t hk
    cases hl : s.lookup k with
    | none =>
      simp only [encodeSubst, HolFiniteMapExact.lookup_map2, hl, Option.map_none] at hk
      cases hk
    | some v =>
      simp only [encodeSubst, HolFiniteMapExact.lookup_map2, hl, Option.map_some,
        Option.some.injEq] at hk
      subst hk
      rw [checkTerm_encodeType]
      have hv := h k (by simp [hl])
      simpa [hl] using hv

/-- Walking a checked variable keeps the encoded checked-type predicate. -/
private theorem vwalkCheck (s : HolFiniteMapExact Nat (Term Atom)) (hw : wfs s)
    (tvs : Nat) (uvs : Nat → Prop) (hs : checkSubst tvs uvs s)
    (v : Nat) (hv : checkTerm tvs uvs (.var v)) :
    checkTerm tvs uvs (vwalk s v) := by
  have hwf : WellFounded (vR s) := hw
  induction v using hwf.induction with
  | h v ih =>
    rw [vwalkEq s hw v]
    cases hlook : s.lookup v with
    | none => exact hv
    | some t =>
      cases t with
      | var u =>
        have hu : checkTerm tvs uvs (.var u) := hs v (.var u) hlook
        exact ih u (by simp [vR, hlook, vars]) hu
      | pair a b => exact hs v (.pair a b) hlook
      | const c => exact hs v (.const c) hlook

/-- Walking checked terms keeps the encoded checked-type predicate. -/
private theorem walkCheck (s : HolFiniteMapExact Nat (Term Atom)) (hw : wfs s)
    (tvs : Nat) (uvs : Nat → Prop) (hs : checkSubst tvs uvs s)
    (t : Term Atom) (ht : checkTerm tvs uvs t) :
    checkTerm tvs uvs (walk s t) := by
  cases t with
  | var v => exact vwalkCheck s hw tvs uvs hs v ht
  | pair a b => exact ht
  | const c => exact ht

/-- Updating a substitution at a key with a checked term keeps `checkSubst`. -/
private theorem checkSubst_updateEq (s : HolFiniteMapExact Nat (Term Atom))
    (tvs : Nat) (uvs : Nat → Prop) (v : Nat) (t : Term Atom)
    (hs : checkSubst tvs uvs s) (ht : checkTerm tvs uvs t) :
    checkSubst tvs uvs (s.updateEq (v, t)) := by
  intro k x hk
  by_cases hkv : k = v
  · subst hkv
    simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ↓reduceIte] at hk
    cases hk
    exact ht
  · simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, hkv] at hk
    exact hs k x hk

private theorem tunifyAuxCheck :
    ∀ (s : HolFiniteMapExact Nat (Term Atom)) (t1 t2 : Term Atom),
      wfs s → ∀ (tvs : Nat) (uvs : Nat → Prop),
        checkSubst tvs uvs s → checkTerm tvs uvs t1 → checkTerm tvs uvs t2 →
        ∀ sx, tunifyAux s t1 t2 = some sx → checkSubst tvs uvs sx := by
  intro s t1 t2
  let P := fun (s : HolFiniteMapExact Nat (Term Atom)) (t1 t2 : Term Atom) =>
    wfs s → ∀ (tvs : Nat) (uvs : Nat → Prop),
      checkSubst tvs uvs s → checkTerm tvs uvs t1 → checkTerm tvs uvs t2 →
      ∀ sx, tunifyAux s t1 t2 = some sx → checkSubst tvs uvs sx
  change P s t1 t2
  refine tunifyAuxInd P ?_ s t1 t2
  intro s t1 t2 ih hw tvs uvs hs ht1 ht2 sx result
  rw [tunifyAuxEquation s t1 t2 hw] at result
  have hw1 := walkCheck s hw tvs uvs hs t1 ht1
  have hw2 := walkCheck s hw tvs uvs hs t2 ht2
  cases l : walk s t1
  all_goals cases r : walk s t2
  all_goals simp only [l, r] at result hw1 hw2
  case var.var v1 v2 =>
    by_cases same : v1 = v2
    · simp [same] at result
      cases result
      exact hs
    · simp [same] at result
      cases result
      exact checkSubst_updateEq s tvs uvs v1 (.var v2) hs hw2
  case var.pair v a b =>
    by_cases occurs : Oc s (.pair a b) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact checkSubst_updateEq s tvs uvs v (.pair a b) hs hw2
  case var.const v c =>
    by_cases occurs : Oc s (.const c) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact checkSubst_updateEq s tvs uvs v (.const c) hs hw2
  case pair.var a d v =>
    by_cases occurs : Oc s (.pair a d) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact checkSubst_updateEq s tvs uvs v (.pair a d) hs hw1
  case const.var c v =>
    by_cases occurs : Oc s (.const c) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact checkSubst_updateEq s tvs uvs v (.const c) hs hw1
  case pair.pair a d b e =>
    simp only [checkTerm] at hw1 hw2
    obtain ⟨ha, hd⟩ := hw1
    obtain ⟨hb, he⟩ := hw2
    cases first : tunifyAux s a b with
    | none => simp [first] at result
    | some mid =>
      simp only [first, Option.bind] at result
      have hmid := ih.2 a d b e ⟨hw, l, r⟩ hw tvs uvs hs ha hb mid first
      have hwmid := (tunifyAuxUP s a b mid ⟨hw, first⟩).1
      exact ih.1 a d b e mid ⟨hw, l, r, first⟩ hwmid tvs uvs hmid hd he sx result
  case pair.const a d c =>
    simp at result
  case const.pair c a d =>
    simp at result
  case const.const c1 c2 =>
    by_cases same : c1 = c2
    · simp [same] at result
      cases result
      exact hs
    · simp [same] at result

/-- The source unification check-s preservation through the encoded model. -/
private theorem tUnifyModelCheck (s : HolFiniteMapExact Nat InferT) (t1 t2 : InferT)
    (tvs : Nat) (uvs : Nat → Prop) (s' : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ checkS tvs uvs s ∧ checkT tvs uvs t1 ∧ checkT tvs uvs t2 ∧
      tUnifyModel s t1 t2 = some s') :
    checkS tvs uvs s' := by
  rcases h with ⟨hw, hs, h1, h2, huni⟩
  have hencoded := encodeUnifyModelAll 0 (encodeSubst s) (encodeInferT t1) (encodeInferT t2)
    s t1 t2 ⟨rfl, Or.inl ⟨rfl, rfl⟩, hw⟩
  rw [huni] at hencoded
  simp only [Option.map_some] at hencoded
  have hcs := (checkSubst_encodeSubst tvs uvs s).2 hs
  have hct1 := (checkTerm_encodeType tvs uvs t1).2 h1
  have hct2 := (checkTerm_encodeType tvs uvs t2).2 h2
  have hres := tunifyAuxCheck (encodeSubst s) (encodeInferT t1) (encodeInferT t2)
    hw tvs uvs hcs hct1 hct2 (encodeSubst s') hencoded
  exact (checkSubst_encodeSubst tvs uvs s').1 hres

/-- The canonical input substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyCheckS_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical result substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyCheckS_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_unify_check_s`: unification preserves the checked-type
predicate of the substitution. The unification model is equal to HOL's
definition for well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a choice.
Length note: HOL is 63 lines (12 for `t_unify_check_s` plus 51 for its local
helper); the Lean total is 310 lines in UnifyCheck.lean with the shared
encoding helpers counted once (4.9x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_unify_check_s"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem tUnifyCheckS (s1 : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (uvs : Nat → Prop) (t1 t2 : InferT) (s2 : HolFiniteMapExact Nat InferT)
    (h : tUnifyModel s1 t1 t2 = some s2 ∧ tWfs s1 ∧ checkS tvs uvs s1 ∧
      checkT tvs uvs t1 ∧ checkT tvs uvs t2) :
    checkS tvs uvs s2 := by
  rcases h with ⟨huni, hw, hs, h1, h2⟩
  exact tUnifyModelCheck s1 t1 t2 tvs uvs s2 ⟨hw, hs, h1, h2, huni⟩

/-- The canonical input substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsCheckS_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical result substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsCheckS_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `pure_add_constraints_check_s`: completing a list of constraints
keeps the result substitution checked. Equal to HOL's definition for
well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a choice.
Length note: HOL is 17 lines; the Lean total is 310 lines in UnifyCheck.lean
shared with `t_unify_check_s` (18.2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "pure_add_constraints_check_s"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem pureAddConstraintsCheckS (s1 : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (uvs : Nat) (ts : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (h : pureAddConstraints s1 ts s2 ∧ tWfs s1 ∧
      (∀ p, p ∈ ts → checkT tvs (fun k => k < uvs) p.1 ∧
        checkT tvs (fun k => k < uvs) p.2) ∧
      checkS tvs (fun k => k < uvs) s1) :
    checkS tvs (fun k => k < uvs) s2 := by
  induction ts generalizing s1 with
  | nil =>
    rcases h with ⟨hp, _, _, hcs⟩
    simp only [pureAddConstraints] at hp
    cases hp
    exact hcs
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hp, hw, hevery, hcs⟩
    have hhead := hevery (a, b) (by simp)
    have htail : ∀ q, q ∈ rest → checkT tvs (fun k => k < uvs) q.1 ∧
        checkT tvs (fun k => k < uvs) q.2 := by
      intro q hq
      exact hevery q (by simp [hq])
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hmid := tUnifyCheckS s1 tvs (fun k => k < uvs) a b mid
      ⟨huni, hw, hcs, hhead.1, hhead.2⟩
    have hwmid := tUnifyWfs s1 a b mid ⟨hw, huni⟩
    exact ih mid ⟨hrest, hwmid, htail, hmid⟩

/-- The canonical input substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyCheckSHelp_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical result substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyCheckSHelp_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport = s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

private theorem tsUnifyModelCheck (s : HolFiniteMapExact Nat InferT)
    (ts1 ts2 : List InferT) (tvs : Nat) (uvs : Nat → Prop)
    (s2 : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ checkS tvs uvs s ∧ (∀ t ∈ ts1, checkT tvs uvs t) ∧
      (∀ t ∈ ts2, checkT tvs uvs t) ∧ tsUnifyModel s ts1 ts2 = some s2) :
    checkS tvs uvs s2 := by
  induction ts1 generalizing s ts2 with
  | nil =>
    cases ts2 with
    | nil =>
      rcases h with ⟨_, hs, _, _, huni⟩
      simp only [tsUnifyModel, Option.some.injEq] at huni
      subst huni
      exact hs
    | cons b bs => simp [tsUnifyModel] at h
  | cons a as ih =>
    cases ts2 with
    | nil => simp [tsUnifyModel] at h
    | cons b bs =>
      rcases h with ⟨hw, hs, hts1, hts2, huniAll⟩
      have ha := hts1 a (by simp)
      have has : ∀ t ∈ as, checkT tvs uvs t := fun t ht => hts1 t (by simp [ht])
      have hb := hts2 b (by simp)
      have hbs : ∀ t ∈ bs, checkT tvs uvs t := fun t ht => hts2 t (by simp [ht])
      simp only [tsUnifyModel] at huniAll
      cases huni : tUnifyModel s a b with
      | none => simp [huni] at huniAll
      | some mid =>
        simp only [huni, Option.bind_some] at huniAll
        have hmid := tUnifyModelCheck s a b tvs uvs mid ⟨hw, hs, ha, hb, huni⟩
        have hwmid := tUnifyWfs s a b mid ⟨hw, huni⟩
        exact ih mid bs ⟨hwmid, hmid, has, hbs, huniAll⟩

/-- Original local `t_unify_check_s_help` (`inferPropsScript.sml:1285`): the
mutual induction form of checked-substitution preservation for single and list
unification. The unification models equal HOL's definitions for well-formed
substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and
Lean makes a choice. Both conjuncts carry HOL's t_wfs premise.
Length note: HOL is 51 lines from the Theorem line through QED (1285-1335);
Lean is 20 lines for the theorem plus the private tsUnifyModelCheck helper (52
lines total, about 1x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_unify_check_s_help"
  (fmap_as_finite_support_parameters := [s, s2])]
theorem tUnifyCheckSHelp :
    (∀ (s : HolFiniteMapExact Nat InferT) (t1 t2 : InferT),
      tWfs s → ∀ (tvs : Nat) (uvs : Nat → Prop)
        (s2 : HolFiniteMapExact Nat InferT),
        (checkS tvs uvs s ∧ checkT tvs uvs t1 ∧ checkT tvs uvs t2 ∧
          tUnifyModel s t1 t2 = some s2) → checkS tvs uvs s2) ∧
    ∀ (s : HolFiniteMapExact Nat InferT) (ts1 ts2 : List InferT),
      tWfs s → ∀ (tvs : Nat) (uvs : Nat → Prop)
        (s2 : HolFiniteMapExact Nat InferT),
        (checkS tvs uvs s ∧ (∀ t ∈ ts1, checkT tvs uvs t) ∧
          (∀ t ∈ ts2, checkT tvs uvs t) ∧ tsUnifyModel s ts1 ts2 = some s2) →
        checkS tvs uvs s2 := by
  constructor
  · intro s t1 t2 hw tvs uvs s2 h
    rcases h with ⟨hs, h1, h2, huni⟩
    exact tUnifyModelCheck s t1 t2 tvs uvs s2 ⟨hw, hs, h1, h2, huni⟩
  · intro s ts1 ts2 hw tvs uvs s2 h
    rcases h with ⟨hs, h1, h2, huni⟩
    exact tsUnifyModelCheck s ts1 ts2 tvs uvs s2
      ⟨hw, hs, h1, h2, huni⟩

end Flapjack.Compiler.Inference.InferProps
