module

public import Flapjack.Compiler.Inference.InferProps.GeneraliseSubst
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Misc.ListEl
public import Flapjack.Misc.FiniteMapRange

@[expose] public section

/-! Existential generalized substitution extension for checked types. -/
namespace Flapjack.Compiler.Inference.InferProps.Generalise
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Infer.Generalise
open Flapjack.Compiler.Inference.Infer.Substitution
open Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification
open Flapjack.HolFiniteMapExact

local instance : Nonempty InferT := ⟨.uvar 0⟩

private theorem tVarsUvar (k v : Nat) : tVars (.uvar k) v ↔ v = k := by
  simp [tVars, encodeInferT, vars]

private theorem memTVarsApp {x : Nat} {a : InferT} {ts : List InferT} (tc : Nat)
    (ha : a ∈ ts) (hx : tVars a x) : tVars (.app ts tc) x := by
  change x ∈ Set.ofPred (tVars (.app ts tc))
  rw [tVarsEqn.2.1]
  exact Set.mem_sUnion.mpr ⟨Set.ofPred (tVars a),
    Set.mem_image_of_mem (fun t => Set.ofPred (tVars t)) (by simpa using ha), hx⟩

private theorem checkTListMem (n : Nat) (uvars : Nat → Prop) (t : InferT)
    (ts : List InferT) : checkTList n uvars ts → t ∈ ts → checkT n uvars t := by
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

private theorem lookupUpdateEq (s : HolFiniteMapExact Nat Nat) (k v : Nat) :
    (s.updateEq (k, v)).lookup k = some v := by
  simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL]
  simp

private theorem lookupUpdateEqNe (s : HolFiniteMapExact Nat Nat) (k v x : Nat)
    (hk : x ≠ k) :
    (s.updateEq (k, v)).lookup x = s.lookup x := by
  simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ite_eq_right hk]

private theorem domainUpdateEq (s : HolFiniteMapExact Nat Nat) (k v : Nat) :
    (s.updateEq (k, v)).domain = insert k s.domain := by
  ext key
  simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, HolFiniteMapExact.domain,
    Set.mem_insert_iff]
  by_cases h : key = k
  · simp [h]
  · simp [h]

private theorem holElAppendLeft {α : Type} [Nonempty α] (l1 l2 : List α) (n : Nat)
    (h : n < l1.length) :
    Flapjack.holEl n (l1 ++ l2) = Flapjack.holEl n l1 := by
  have hlen : n < (l1 ++ l2).length := by
    rw [List.length_append]
    omega
  rw [holEl_eq_getElem n (l1 ++ l2) hlen, holEl_eq_getElem n l1 h]
  simp only [List.getElem_append, h, ↓reduceDIte]

private theorem holElAppendSingle {α : Type} [Nonempty α] (l : List α) (x : α) :
    Flapjack.holEl l.length (l ++ [x]) = x := by
  have hlt : l.length < (l ++ [x]).length := by simp
  rw [holEl_eq_getElem _ _ hlt]
  simp

private theorem lookupLtOfRange {smap : HolFiniteMapExact Nat Nat} {n : Nat}
    (hrange : holFrange smap ⊆ {v | v < n}) {k v : Nat}
    (h : smap.lookup k = some v) : v < n := by
  apply hrange
  rw [inFrange]
  exact ⟨k, by
    change smap.lookup k ≠ none
    simp [h], holFapply_of_lookup h⟩

private theorem generaliseMapRangeBound (m n : Nat) (smap : HolFiniteMapExact Nat Nat)
    (t : InferT) (tvs : Nat) (b : HolFiniteMapExact Nat Nat) (t' : InferT)
    (hrange : holFrange smap ⊆ {v | v < n})
    (h : generaliseMap m n smap t = (tvs, b, t')) :
    holFrange b ⊆ {v | v < tvs + n} := by
  obtain ⟨hsub, _, hnew, _, _⟩ := generaliseSubst.1 t m n smap tvs b t' h
  have hlt : ∀ k v, b.lookup k = some v → v < tvs + n := by
    intro k v hlk
    by_cases hk : k ∈ smap.domain
    · have hlk' : smap.lookup k ≠ none := hk
      cases hsrc : smap.lookup k with
      | none => exact absurd hsrc hlk'
      | some w =>
        have hb := hsub k w hsrc
        rw [hlk] at hb
        cases hb
        have hwlt : v < n := lookupLtOfRange hrange hsrc
        omega
    · have hbdom : k ∈ b.domain := by
        change b.lookup k ≠ none
        simp [hlk]
      obtain ⟨tv, htv, _, hlt⟩ := hnew k ⟨hbdom, hk⟩
      rw [hlk] at htv
      cases htv
      omega
  intro v hv
  rw [inFrange] at hv
  obtain ⟨k, hkdom, hfk⟩ := hv
  cases hb : b.lookup k with
  | none =>
    have hk' : b.lookup k ≠ none := hkdom
    exact absurd hb hk'
  | some w =>
    have hwv : w = v := by
      rw [← hfk]
      exact (holFapply_of_lookup hb).symm
    rw [← hwv]
    exact hlt k w hb

mutual
private theorem generaliseSubstExistType (s : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (hs : tWfs s ∧ ∀ uv, uv ∈ s.domain →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)))
    (t : InferT) :
    ∀ (subst : List InferT) (n : Nat) (smap : HolFiniteMapExact Nat Nat)
      (a : Nat) (b : HolFiniteMapExact Nat Nat) (t' : InferT),
      subst.length = n ∧
      holFrange smap ⊆ {v | v < n} ∧
      (∀ x, x ∈ subst → checkT tvs (fun _ => False) x) ∧
      (∀ x, tVars t x → x ∈ s.domain) ∧
      checkT 0 (fun x => x ∈ s.domain) t ∧
      (∀ x, x ∈ smap.domain →
        Flapjack.holEl (holFapply smap x) subst = tWalkstar s (.uvar x)) ∧
      generaliseMap 0 n smap t = (a, b, t') →
      ∃ subst' : List InferT,
        subst'.length = a ∧
        (∀ x, x ∈ subst' → checkT tvs (fun _ => False) x) ∧
        (∀ x, x ∈ b.domain →
          Flapjack.holEl (holFapply b x) (subst ++ subst') =
            tWalkstar s (.uvar x)) := by
  intro subst n smap a b t' hprem
  rcases hprem with ⟨hlen, hrange, hsubstck, htvar, htcheck, hsmap, hgen⟩
  cases t with
  | varDb k =>
    simp only [generaliseMap, Prod.mk.injEq] at hgen
    obtain ⟨rfl, rfl, rfl⟩ := hgen
    refine ⟨[], ?_, ?_, ?_⟩
    · simp
    · intro x hx
      simp at hx
    · intro x hx
      simpa using hsmap x hx
  | uvar k =>
    cases hlook : smap.lookup k with
    | some v =>
      simp only [generaliseMap, hlook, Prod.mk.injEq] at hgen
      obtain ⟨rfl, rfl, rfl⟩ := hgen
      refine ⟨[], ?_, ?_, ?_⟩
      · simp
      · intro x hx
        simp at hx
      · intro x hx
        simpa using hsmap x hx
    | none =>
      have hzero : 0 ≤ k := Nat.zero_le k
      simp only [generaliseMap, hlook, hzero, ↓reduceIte, Prod.mk.injEq] at hgen
      obtain ⟨rfl, rfl, rfl⟩ := hgen
      have hkdom : k ∈ s.domain := htvar k ((tVarsUvar k k).mpr rfl)
      have hkcheck : checkT tvs (fun _ => False) (tWalkstar s (.uvar k)) :=
        hs.2 k hkdom
      refine ⟨[tWalkstar s (.uvar k)], ?_, ?_, ?_⟩
      · simp
      · intro x hx
        simp only [List.mem_singleton] at hx
        rw [hx]
        exact hkcheck
      · intro x hx
        by_cases hxk : x = k
        · rw [hxk, holFapplyFupdate]
          simp only [↓reduceIte]
          rw [← hlen]
          exact holElAppendSingle subst (tWalkstar s (.uvar k))
        · rw [domainUpdateEq] at hx
          rcases hx with hx | hxmem
          · exact absurd hx hxk
          · cases hsrc : smap.lookup x with
            | none =>
              have hnot : x ∉ smap.domain := by
                change ¬ smap.lookup x ≠ none
                simp [hsrc]
              exact absurd hxmem hnot
            | some w =>
              have hwlt : w < n := lookupLtOfRange hrange hsrc
              have hwlen : w < subst.length := by omega
              simp only [holFapplyFupdate, ite_eq_right hxk, holFapply_of_lookup hsrc]
              rw [holElAppendLeft subst [tWalkstar s (.uvar k)] w hwlen]
              simpa [holFapply_of_lookup hsrc] using hsmap x hxmem
  | app ts tc =>
    cases hlist : generaliseListMap 0 n smap ts with
    | mk count rest =>
      cases rest with
      | mk mid tail =>
        simp only [generaliseMap, hlist, Prod.mk.injEq] at hgen
        obtain ⟨rfl, rfl, rfl⟩ := hgen
        have htlist : ∀ u, u ∈ ts → ∀ x, tVars u x → x ∈ s.domain := by
          intro u hu x hx
          exact htvar x (memTVarsApp tc hu hx)
        have hchecklist : ∀ u, u ∈ ts → checkT 0 (fun x => x ∈ s.domain) u := by
          intro u hu
          exact checkTListMem 0 (fun x => x ∈ s.domain) u ts
            ((checkT_app 0 tc (fun x => x ∈ s.domain) ts).mp htcheck) hu
        exact generaliseSubstExistList s tvs hs ts subst n smap count mid tail
          ⟨hlen, hrange, hsubstck, htlist, hchecklist, hsmap, hlist⟩
termination_by sizeOf t

private theorem generaliseSubstExistList (s : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (hs : tWfs s ∧ ∀ uv, uv ∈ s.domain →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)))
    (ts : List InferT) :
    ∀ (subst : List InferT) (n : Nat) (smap : HolFiniteMapExact Nat Nat)
      (a : Nat) (b : HolFiniteMapExact Nat Nat) (ts' : List InferT),
      subst.length = n ∧
      holFrange smap ⊆ {v | v < n} ∧
      (∀ x, x ∈ subst → checkT tvs (fun _ => False) x) ∧
      (∀ t, t ∈ ts → ∀ x, tVars t x → x ∈ s.domain) ∧
      (∀ t, t ∈ ts → checkT 0 (fun x => x ∈ s.domain) t) ∧
      (∀ x, x ∈ smap.domain →
        Flapjack.holEl (holFapply smap x) subst = tWalkstar s (.uvar x)) ∧
      generaliseListMap 0 n smap ts = (a, b, ts') →
      ∃ subst' : List InferT,
        subst'.length = a ∧
        (∀ x, x ∈ subst' → checkT tvs (fun _ => False) x) ∧
        (∀ x, x ∈ b.domain →
          Flapjack.holEl (holFapply b x) (subst ++ subst') =
            tWalkstar s (.uvar x)) := by
  intro subst n smap a b ts' hprem
  rcases hprem with ⟨hlen, hrange, hsubstck, htvar, htcheck, hsmap, hgen⟩
  cases ts with
  | nil =>
    simp only [generaliseListMap, Prod.mk.injEq] at hgen
    obtain ⟨rfl, rfl, rfl⟩ := hgen
    refine ⟨[], ?_, ?_, ?_⟩
    · simp
    · intro x hx
      simp at hx
    · intro x hx
      simpa using hsmap x hx
  | cons t ts =>
    cases hfirst : generaliseMap 0 n smap t with
    | mk c1 rest1 =>
      cases rest1 with
      | mk s1 t1 =>
        cases hsecond : generaliseListMap 0 (c1 + n) s1 ts with
        | mk c2 rest2 =>
          cases rest2 with
          | mk s2 ts1 =>
            simp only [generaliseListMap, hfirst, hsecond, Prod.mk.injEq] at hgen
            obtain ⟨rfl, rfl, rfl⟩ := hgen
            have htvar_t : ∀ x, tVars t x → x ∈ s.domain := by
              intro x hx
              exact htvar t (by simp) x hx
            have htcheck_t : checkT 0 (fun x => x ∈ s.domain) t :=
              htcheck t (by simp)
            obtain ⟨subst1, hlen1, hcheck1, hb1⟩ :=
              generaliseSubstExistType s tvs hs t subst n smap c1 s1 t1
                ⟨hlen, hrange, hsubstck, htvar_t, htcheck_t, hsmap, hfirst⟩
            have hrange1 : holFrange s1 ⊆ {v | v < c1 + n} :=
              generaliseMapRangeBound 0 n smap t c1 s1 t1 hrange hfirst
            have hsubstck1 : ∀ x, x ∈ subst ++ subst1 →
                checkT tvs (fun _ => False) x := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hsubstck x hx
              · exact hcheck1 x hx
            have htvar_rest : ∀ u, u ∈ ts → ∀ x, tVars u x → x ∈ s.domain := by
              intro u hu x hx
              exact htvar u (by simp [hu]) x hx
            have htcheck_rest : ∀ u, u ∈ ts →
                checkT 0 (fun x => x ∈ s.domain) u := by
              intro u hu
              exact htcheck u (by simp [hu])
            have hmid : ∀ x, x ∈ s1.domain →
                Flapjack.holEl (holFapply s1 x) (subst ++ subst1) =
                  tWalkstar s (.uvar x) := hb1
            obtain ⟨subst2, hlen2, hcheck2, hb2⟩ :=
              generaliseSubstExistList s tvs hs ts (subst ++ subst1) (c1 + n) s1
                c2 s2 ts1
                ⟨by simp [List.length_append, hlen, hlen1, Nat.add_comm],
                  hrange1, hsubstck1, htvar_rest, htcheck_rest, hmid, hsecond⟩
            refine ⟨subst1 ++ subst2, ?_, ?_, ?_⟩
            · simp [List.length_append, hlen1, hlen2]
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hcheck1 x hx
              · exact hcheck2 x hx
            · intro x hx
              have h := hb2 x hx
              simpa only [List.append_assoc] using h
termination_by sizeOf ts
end

/-- The canonical input map parameter `s` survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseSubstExist_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical generalization map `smap` survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseSubstExist_smap
    (smap : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad smap)).lookup key =
        smap.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad smap)).finiteSupport =
        smap.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad smap) = smap := by
  cases smap
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical output map `b` survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseSubstExist_b
    (b : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).lookup key =
        b.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).finiteSupport =
        b.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b) = b := by
  cases b
  exact ⟨rfl, rfl, rfl⟩

/-- Original `generalise_subst_exist`: every checked generalized type or list of
types can be extended by a substitution completing the generalized map. The
constraint-completion relation uses `tUnifyModel` and `tWalkstar`, equal to
HOL's definitions for well-formed substitutions only; outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. The theorem carries the
tWfs s premise.
Length note: HOL is 85 lines from the Theorem line through QED; the Lean file
totals 390 lines including the mutual helpers and witnesses (4.6x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_subst_exist"
  (fmap_as_finite_support_parameters := [s, smap, b])]
theorem generaliseSubstExist (s : HolFiniteMapExact Nat InferT) (tvs : Nat)
    (hs : tWfs s ∧ ∀ uv, uv ∈ s.domain →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv))) :
    (∀ (t : InferT) (subst : List InferT) (n : Nat)
      (smap : HolFiniteMapExact Nat Nat) (a : Nat)
      (b : HolFiniteMapExact Nat Nat) (t' : InferT),
      subst.length = n ∧
      holFrange smap ⊆ {v | v < n} ∧
      (∀ x, x ∈ subst → checkT tvs (fun _ => False) x) ∧
      (∀ x, tVars t x → x ∈ s.domain) ∧
      checkT 0 (fun x => x ∈ s.domain) t ∧
      (∀ x, x ∈ smap.domain →
        Flapjack.holEl (holFapply smap x) subst = tWalkstar s (.uvar x)) ∧
      generaliseMap 0 n smap t = (a, b, t') →
      ∃ subst' : List InferT,
        subst'.length = a ∧
        (∀ x, x ∈ subst' → checkT tvs (fun _ => False) x) ∧
        (∀ x, x ∈ b.domain →
          Flapjack.holEl (holFapply b x) (subst ++ subst') =
            tWalkstar s (.uvar x))) ∧
    (∀ (ts : List InferT) (subst : List InferT) (n : Nat)
      (smap : HolFiniteMapExact Nat Nat) (a : Nat)
      (b : HolFiniteMapExact Nat Nat) (ts' : List InferT),
      subst.length = n ∧
      holFrange smap ⊆ {v | v < n} ∧
      (∀ x, x ∈ subst → checkT tvs (fun _ => False) x) ∧
      (∀ t, t ∈ ts → ∀ x, tVars t x → x ∈ s.domain) ∧
      (∀ t, t ∈ ts → checkT 0 (fun x => x ∈ s.domain) t) ∧
      (∀ x, x ∈ smap.domain →
        Flapjack.holEl (holFapply smap x) subst = tWalkstar s (.uvar x)) ∧
      generaliseListMap 0 n smap ts = (a, b, ts') →
      ∃ subst' : List InferT,
        subst'.length = a ∧
        (∀ x, x ∈ subst' → checkT tvs (fun _ => False) x) ∧
        (∀ x, x ∈ b.domain →
          Flapjack.holEl (holFapply b x) (subst ++ subst') =
            tWalkstar s (.uvar x))) :=
  ⟨generaliseSubstExistType s tvs hs, generaliseSubstExistList s tvs hs⟩

end Flapjack.Compiler.Inference.InferProps.Generalise
