module

public import Flapjack.Compiler.Inference.InferProps.InfTidsBounds
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Unify.EncodingInvariant
public import Flapjack.Compiler.Inference.Unify.ListUnification
public import Flapjack.Compiler.Inference.Unify.Unification.Soundness
public import Flapjack.Compiler.Inference.InferProps.Constraints

@[expose] public section

/-! Identifier-set preservation for unification and constraint lists. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Infer.Completion
open Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification

/-- Every encoded first-order term stays inside the identifier set: only
application tags contribute identifiers, while variables and list markers do
not. -/
private def closedTids (tids : Nat → Prop) : Term Atom → Prop
  | .var _ => True
  | .const (.tcTag n) => tids n
  | .const _ => True
  | .pair a b => closedTids tids a ∧ closedTids tids b

/-- Membership form of the list identifier union. -/
theorem infSetTidsList_iff (ts : List InferT) (id : Nat) :
    infSetTidsList ts id ↔ ∃ t ∈ ts, infSetTids t id := by
  induction ts with
  | nil => simp [infSetTidsList]
  | cons t ts ih =>
    simp only [infSetTidsList, ih]
    constructor
    · intro h
      rcases h with h | ⟨s, hs, hid⟩
      · exact ⟨t, by simp, h⟩
      · exact ⟨s, by simp [hs], hid⟩
    · rintro ⟨s, hs, hid⟩
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact Or.inl hid
      · exact Or.inr ⟨s, hs, hid⟩

mutual
private theorem closedTids_encodeType (tids : Nat → Prop) (t : InferT) :
    closedTids tids (encodeInferT t) ↔ infSetTidsSubset tids t := by
  cases t with
  | varDb n => simp [encodeInferT, closedTids, infSetTidsSubset, infSetTids]
  | uvar n => simp [encodeInferT, closedTids, infSetTidsSubset, infSetTids]
  | app ts tc =>
    simp only [encodeInferT, closedTids, infSetTidsSubset, infSetTids]
    have hlist := closedTids_encodeList tids ts
    constructor
    · rintro ⟨_, htc, hts⟩ id hid
      rcases hid with rfl | hlistid
      · exact htc
      · obtain ⟨u, hu, hiu⟩ := (infSetTidsList_iff ts id).mp hlistid
        exact (hlist.mp hts) u hu id hiu
    · intro h
      refine ⟨trivial, h tc (Or.inl rfl), ?_⟩
      rw [hlist]
      intro u hu id hid
      exact h id (Or.inr ((infSetTidsList_iff ts id).mpr ⟨u, hu, hid⟩))
termination_by sizeOf t

private theorem closedTids_encodeList (tids : Nat → Prop) (ts : List InferT) :
    closedTids tids (encodeInferTs ts) ↔
      ∀ t ∈ ts, infSetTidsSubset tids t := by
  cases ts with
  | nil => simp [encodeInferTs, closedTids]
  | cons t ts =>
    simp only [encodeInferTs, closedTids]
    rw [closedTids_encodeType tids t, closedTids_encodeList tids ts]
    constructor
    · rintro ⟨ht, hts⟩ u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ht
      · exact hts u hu
    · intro h
      exact ⟨fun id hid => h t (by simp) id hid,
        fun u hu => h u (by simp [hu])⟩
termination_by sizeOf ts
end

private theorem closedSubst_encodeSubst_iff (tids : Nat → Prop)
    (s : HolFiniteMapExact Nat InferT) :
    (∀ k t, (encodeSubst s).lookup k = some t → closedTids tids t) ↔
      infSetTidsSubst tids s := by
  constructor
  · intro h t ⟨k, hk⟩
    have hkenc : (encodeSubst s).lookup k = some (encodeInferT t) := by
      simp [encodeSubst, HolFiniteMapExact.lookup_map2, hk]
    exact (closedTids_encodeType tids t).mp (h k (encodeInferT t) hkenc)
  · intro h k t hk
    cases hl : s.lookup k with
    | none =>
      simp only [encodeSubst, HolFiniteMapExact.lookup_map2, hl, Option.map_none] at hk
      cases hk
    | some v =>
      simp only [encodeSubst, HolFiniteMapExact.lookup_map2, hl, Option.map_some,
        Option.some.injEq] at hk
      subst hk
      exact (closedTids_encodeType tids v).mpr (h v ⟨k, hl⟩)

private theorem vwalkClosed (s : HolFiniteMapExact Nat (Term Atom)) (hw : wfs s)
    (tids : Nat → Prop)
    (hs : ∀ k t, s.lookup k = some t → closedTids tids t) (v : Nat)
    (hv : closedTids tids (.var v)) : closedTids tids (vwalk s v) := by
  have hwf : WellFounded (vR s) := hw
  induction v using hwf.induction with
  | h v ih =>
    rw [vwalkEq s hw v]
    cases hlook : s.lookup v with
    | none => exact hv
    | some t =>
      cases t with
      | var u =>
        have hu : closedTids tids (.var u) := hs v (.var u) hlook
        exact ih u (by simp [vR, hlook, vars]) hu
      | pair a b => exact hs v (.pair a b) hlook
      | const c => exact hs v (.const c) hlook

private theorem walkClosed (s : HolFiniteMapExact Nat (Term Atom)) (hw : wfs s)
    (tids : Nat → Prop)
    (hs : ∀ k t, s.lookup k = some t → closedTids tids t) (t : Term Atom)
    (ht : closedTids tids t) : closedTids tids (walk s t) := by
  cases t with
  | var v => exact vwalkClosed s hw tids hs v ht
  | pair a b => exact ht
  | const c => exact ht

private theorem closedSubst_updateEq (s : HolFiniteMapExact Nat (Term Atom))
    (tids : Nat → Prop)
    (hs : ∀ k t, s.lookup k = some t → closedTids tids t)
    (v : Nat) (t : Term Atom) (ht : closedTids tids t) :
    ∀ k x, (s.updateEq (v, t)).lookup k = some x → closedTids tids x := by
  intro k x hk
  by_cases hkv : k = v
  · subst hkv
    simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ↓reduceIte] at hk
    cases hk
    exact ht
  · simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, hkv] at hk
    exact hs k x hk

private theorem tunifyAuxClosed (tids : Nat → Prop) :
    ∀ (s : HolFiniteMapExact Nat (Term Atom)) (t1 t2 : Term Atom),
      wfs s → ∀ (_hs : ∀ k t, s.lookup k = some t → closedTids tids t)
      (_ht1 : closedTids tids t1) (_ht2 : closedTids tids t2)
      (sx : HolFiniteMapExact Nat (Term Atom)),
      tunifyAux s t1 t2 = some sx →
      ∀ k t, sx.lookup k = some t → closedTids tids t := by
  intro s t1 t2
  let P := fun (s : HolFiniteMapExact Nat (Term Atom)) (t1 t2 : Term Atom) =>
    wfs s → ∀ (_hs : ∀ k t, s.lookup k = some t → closedTids tids t)
      (_ht1 : closedTids tids t1) (_ht2 : closedTids tids t2)
      (sx : HolFiniteMapExact Nat (Term Atom)),
      tunifyAux s t1 t2 = some sx →
      ∀ k t, sx.lookup k = some t → closedTids tids t
  change P s t1 t2
  refine tunifyAuxInd P ?_ s t1 t2
  intro s t1 t2 ih hw hs ht1 ht2 sx result
  rw [tunifyAuxEquation s t1 t2 hw] at result
  have hw1 := walkClosed s hw tids hs t1 ht1
  have hw2 := walkClosed s hw tids hs t2 ht2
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
      exact closedSubst_updateEq s tids hs v1 (.var v2) trivial
  case var.pair v a b =>
    by_cases occurs : Oc s (.pair a b) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact closedSubst_updateEq s tids hs v (.pair a b) hw2
  case var.const v c =>
    by_cases occurs : Oc s (.const c) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact closedSubst_updateEq s tids hs v (.const c) hw2
  case pair.var a d v =>
    by_cases occurs : Oc s (.pair a d) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact closedSubst_updateEq s tids hs v (.pair a d) hw1
  case const.var c v =>
    by_cases occurs : Oc s (.const c) v
    · simp [occurs] at result
    · simp [occurs] at result
      cases result
      exact closedSubst_updateEq s tids hs v (.const c) hw1
  case pair.pair a d b e =>
    simp only [closedTids] at hw1 hw2
    obtain ⟨ha, hd⟩ := hw1
    obtain ⟨hb, he⟩ := hw2
    cases first : tunifyAux s a b with
    | none => simp [first] at result
    | some mid =>
      simp only [first, Option.bind] at result
      have hmid := ih.2 a d b e ⟨hw, l, r⟩ hw hs ha hb mid first
      have hwmid := (tunifyAuxUP s a b mid ⟨hw, first⟩).1
      exact ih.1 a d b e mid ⟨hw, l, r, first⟩ hwmid hmid hd he sx result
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

private theorem tUnifyModelSetTids (s : HolFiniteMapExact Nat InferT)
    (t1 t2 : InferT) (s' : HolFiniteMapExact Nat InferT) (tids : Nat → Prop)
    (h : tWfs s ∧ infSetTidsSubst tids s ∧ infSetTidsSubset tids t1 ∧
      infSetTidsSubset tids t2 ∧ tUnifyModel s t1 t2 = some s') :
    infSetTidsSubst tids s' := by
  rcases h with ⟨hw, hsub, ht1, ht2, huni⟩
  have hencoded := encodeUnifyModelAll 0 (encodeSubst s) (encodeInferT t1) (encodeInferT t2)
    s t1 t2 ⟨rfl, Or.inl ⟨rfl, rfl⟩, hw⟩
  rw [huni] at hencoded
  simp only [Option.map_some] at hencoded
  have hcs := (closedSubst_encodeSubst_iff tids s).2 hsub
  have hct1 := (closedTids_encodeType tids t1).2 ht1
  have hct2 := (closedTids_encodeType tids t2).2 ht2
  have hres := tunifyAuxClosed tids (encodeSubst s) (encodeInferT t1) (encodeInferT t2)
    hw hcs hct1 hct2 (encodeSubst s') hencoded
  exact (closedSubst_encodeSubst_iff tids s').1 hres

private theorem tsUnifyModelSetTids (s : HolFiniteMapExact Nat InferT)
    (ts1 ts2 : List InferT) (s' : HolFiniteMapExact Nat InferT) (tids : Nat → Prop)
    (h : tWfs s ∧ infSetTidsSubst tids s ∧
      (∀ t ∈ ts1, infSetTidsSubset tids t) ∧
      (∀ t ∈ ts2, infSetTidsSubset tids t) ∧ tsUnifyModel s ts1 ts2 = some s') :
    infSetTidsSubst tids s' := by
  induction ts1 generalizing s ts2 with
  | nil =>
    cases ts2 with
    | nil =>
      rcases h with ⟨_, hsub, _, _, heq⟩
      simp only [tsUnifyModel, Option.some.injEq] at heq
      exact heq ▸ hsub
    | cons y ys => simp [tsUnifyModel] at h
  | cons x xs ih =>
    cases ts2 with
    | nil => simp [tsUnifyModel] at h
    | cons y ys =>
      rcases h with ⟨hw, hsub, h1, h2, hrun⟩
      simp only [tsUnifyModel] at hrun
      cases huni : tUnifyModel s x y with
      | none => simp [huni] at hrun
      | some mid =>
        simp only [huni, Option.bind] at hrun
        have hx := h1 x (by simp)
        have hy := h2 y (by simp)
        have hmid := tUnifyModelSetTids s x y mid tids ⟨hw, hsub, hx, hy, huni⟩
        have hwmid := tUnifyWfs s x y mid ⟨hw, huni⟩
        exact ih mid ys ⟨hwmid, hmid, (fun t ht => h1 t (by simp [ht])),
          (fun t ht => h2 t (by simp [ht])), hrun⟩

/-- The canonical input substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifySetTids_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical result substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifySetTids_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_unify_set_tids`: a successful type or list unification stays
inside the substitution's identifier set. The unification model is equal to
HOL's definition for well-formed substitutions only. Outside t_wfs HOL leaves
t_unify unspecified and Lean makes a choice.
Length note: HOL is 27 lines from the Theorem line through QED (3550-3576),
with pure_add_constraints_set_tids (13 lines) the pair is 40 lines. The Lean
file totals 375 lines including the encoded closed-term walk, both theorems
and witnesses (about 9.4x the pair). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_unify_set_tids"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem tUnifySetTids (tids : Nat → Prop) :
    (∀ (s : HolFiniteMapExact Nat InferT) (t1 t2 : InferT),
      tWfs s → ∀ (s0 : HolFiniteMapExact Nat InferT),
        (infSetTidsSubst tids s ∧ infSetTidsSubset tids t1 ∧
          infSetTidsSubset tids t2 ∧ tUnifyModel s t1 t2 = some s0) →
          infSetTidsSubst tids s0) ∧
    (∀ (s : HolFiniteMapExact Nat InferT) (ts1 ts2 : List InferT),
      tWfs s → ∀ (s0 : HolFiniteMapExact Nat InferT),
        (infSetTidsSubst tids s ∧ (∀ t ∈ ts1, infSetTidsSubset tids t) ∧
          (∀ t ∈ ts2, infSetTidsSubset tids t) ∧
          tsUnifyModel s ts1 ts2 = some s0) →
          infSetTidsSubst tids s0) := by
  constructor
  · intro s t1 t2 hw s0 h
    exact tUnifyModelSetTids s t1 t2 s0 tids ⟨hw, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · intro s ts1 ts2 hw s0 h
    exact tsUnifyModelSetTids s ts1 ts2 s0 tids ⟨hw, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The canonical input substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSetTids_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical result substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSetTids_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `pure_add_constraints_set_tids`: adding a constraint list from a
well-formed substitution stays inside the identifier set. The constraint model
uses tUnifyModel, equal to HOL's definitions for well-formed substitutions
only. Outside t_wfs HOL leaves t_unify unspecified and Lean makes a choice.
Length note: HOL is 13 lines (3578-3590). The Lean file totals 375 lines shared
with tUnifySetTids (28.8x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "pure_add_constraints_set_tids"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem pureAddConstraintsSetTids (s1 : HolFiniteMapExact Nat InferT)
    (ls : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (tids : Nat → Prop)
    (h : tWfs s1 ∧ (∀ t ∈ ls.map Prod.fst, infSetTidsSubset tids t) ∧
      (∀ t ∈ ls.map Prod.snd, infSetTidsSubset tids t) ∧ infSetTidsSubst tids s1 ∧
      pureAddConstraints s1 ls s2) :
    infSetTidsSubst tids s2 := by
  induction ls generalizing s1 with
  | nil =>
    rcases h with ⟨_, _, _, hsub, hp⟩
    simp only [pureAddConstraints] at hp
    cases hp
    exact hsub
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, h1, h2, hsub, hp⟩
    have ha := h1 a (List.mem_map.mpr ⟨(a, b), by simp, rfl⟩)
    have hb := h2 b (List.mem_map.mpr ⟨(a, b), by simp, rfl⟩)
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hmid := tUnifyModelSetTids s1 a b mid tids ⟨hw, hsub, ha, hb, huni⟩
    have hwmid := tUnifyWfs s1 a b mid ⟨hw, huni⟩
    exact ih mid ⟨hwmid,
      (fun t ht => h1 t (by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        exact List.mem_map.mpr ⟨q, by simp [hq], rfl⟩)),
      (fun t ht => h2 t (by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        exact List.mem_map.mpr ⟨q, by simp [hq], rfl⟩)), hmid, hrest⟩

end Flapjack.Compiler.Inference.InferProps
