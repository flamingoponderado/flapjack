module

public import Flapjack.Compiler.Inference.InferProps.GeneraliseSubst
public import Flapjack.Compiler.Inference.InferProps.InfTidsBounds
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.SubstVar
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Infer.Substitution
public import Flapjack.Compiler.Inference.Unify.Walkstar.NoVars
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Compiler.Inference.Unify.Walkstar.Induction
public import Flapjack.Compiler.Inference.Unify.Walk
public import Flapjack.Compiler.Inference.Unify.Walk.Term
public import Flapjack.Compiler.Inference.Unify.Vars
public import Flapjack.Compiler.Inference.Unify.Substitution
public import Flapjack.Compiler.Inference.Unify.ListUnification
public import Flapjack.Compiler.Inference.Unify.Extension
public import Flapjack.Compiler.Inference.Unify.Occurs.Encoding
public import Flapjack.Misc.FunFmap
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.FiniteMap.CardinalityExact
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.FiniteMap.DomExact
public import Flapjack.FiniteMap.UpdateListExact

@[expose] public section

/-! Completion of generalized type inference for well-formed substitutions. -/
namespace Flapjack.Compiler.Inference.InferProps.Generalise
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Infer.Generalise
open Flapjack.Compiler.Inference.Infer.Substitution
open Flapjack.Compiler.Inference.Infer.Completion
open Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification
open Flapjack.HolFiniteMapExact
open Flapjack

local instance : Nonempty InferT := ⟨.uvar 0⟩

private theorem notTVarsVarDb (n y : Nat) : ¬ tVars (.varDb n) y := by
  simp [tVars, encodeInferT, vars]

private theorem notTVarsAppNil (tc y : Nat) : ¬ tVars (.app [] tc) y := by
  intro h
  have hm : y ∈ Set.ofPred (tVars (.app [] tc)) := h
  rw [tVarsEqn.2.1 ([] : List InferT) tc] at hm
  simp at hm

private theorem map_fst_map_keep {α β γ : Type} (f : α × β → γ)
    (ts : List (α × β)) :
    (ts.map (fun p => (p.1, f p))).map Prod.fst = ts.map Prod.fst := by
  induction ts with
  | nil => rfl
  | cons p rest ih => simp [ih]

private theorem map_fst_map_const {α β : Type} (v : β) (keys : List α) :
    (keys.map (fun k => (k, v))).map Prod.fst = keys := by
  induction keys with
  | nil => rfl
  | cons k rest ih => simp [ih]

private noncomputable def mapEntries {α β : Type} (m : HolFiniteMapExact α β) :
    List (α × β) := by
  classical
  exact m.domain_finite.toFinset.toList.filterMap
    (fun key => (m.lookup key).map (fun value => (key, value)))

private theorem mem_mapEntries_iff {α β : Type} (m : HolFiniteMapExact α β)
    (k : α) (v : β) :
    (k, v) ∈ mapEntries m ↔ m.lookup k = some v := by
  classical
  unfold mapEntries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨key, _, hmap⟩
    cases hlook : m.lookup key with
    | none => simp [hlook] at hmap
    | some value =>
      rw [hlook] at hmap
      have hp : (key, value) = (k, v) := Option.some.inj (by simpa using hmap)
      obtain ⟨rfl, rfl⟩ := hp
      exact hlook
  · intro hlook
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_toList, Set.Finite.mem_toFinset]
      change m.lookup k ≠ none
      simp [hlook]
    · simp [hlook]

private theorem filterMap_fst_nodup {α β : Type} (f : α → Option (α × β))
    (hf : ∀ k w, f k = some w → w.1 = k) (ks : List α) (hnodup : ks.Nodup) :
    ((ks.filterMap f).map Prod.fst).Nodup := by
  induction ks with
  | nil => simp
  | cons k rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hk, hrest⟩ := hnodup
    simp only [List.filterMap_cons]
    cases hfk : f k with
    | none => simpa using ih hrest
    | some w =>
      have hw : w.1 = k := hf k w hfk
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hp1⟩ := hmem
      rw [List.mem_filterMap] at hp
      obtain ⟨a, ha, hfa⟩ := hp
      have hpa : p.1 = a := by
        rw [← hf a p hfa]
      have haeq : a = k := by
        rw [← hpa, hp1, hw]
      subst haeq
      exact hk ha

private theorem mapEntries_map_fst_nodup {α β : Type} (m : HolFiniteMapExact α β) :
    ((mapEntries m).map Prod.fst).Nodup := by
  classical
  unfold mapEntries
  apply filterMap_fst_nodup (fun k => (m.lookup k).map (fun v => (k, v)))
  · intro k w hw
    cases hlk : m.lookup k with
    | none => simp [hlk] at hw
    | some v =>
      rw [hlk] at hw
      have hpair : (k, v) = w := Option.some.inj (by simpa using hw)
      rw [← hpair]
  · exact Finset.nodup_toList _

private theorem exists_mem_of_mem_fst {α β : Type} {entries : List (α × β)} {k : α}
    (h : k ∈ entries.map Prod.fst) : ∃ v, (k, v) ∈ entries := by
  obtain ⟨⟨pk, pv⟩, hp, hpk⟩ := List.mem_map.mp h
  have hpk' : pk = k := by simpa using hpk
  subst pk
  exact ⟨pv, hp⟩

private theorem lookup_updateListEq_eq_of_mem {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (entries : List (α × β))
    (hnodup : (entries.map Prod.fst).Nodup)
    {k : α} {v : β} (hmem : (k, v) ∈ entries) :
    (m.updateListEq entries).lookup k = some v := by
  rw [HolFiniteMapExact.lookup_updateListEq_some]
  left
  have hnodupRev : ((entries.reverse).map Prod.fst).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnodup
  have hmemRev : (k, v) ∈ entries.reverse := List.mem_reverse.mpr hmem
  exact holALookup_of_distinct_member entries.reverse k v ⟨hnodupRev, hmemRev⟩

private theorem lookup_updateListEq_not_mem {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (entries : List (α × β)) {k : α}
    (hnot : k ∉ entries.map Prod.fst) :
    (m.updateListEq entries).lookup k = m.lookup k := by
  rw [HolFiniteMapExact.lookup_updateListEq]
  exact FLOOKUP_FUPDATE_LIST_HOL_not_mem m.lookup entries k hnot

private theorem lookup_empty_updateListEq_of_not_mem {α β : Type} [DecidableEq α]
    (entries : List (α × β)) {k : α} (hnot : k ∉ entries.map Prod.fst) :
    ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq entries).lookup k =
      none := by
  rw [lookup_updateListEq_not_mem _ entries hnot]
  rfl

private theorem lookup_updateListEq_empty_mapEntries {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (key : α) :
    ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq (mapEntries m)).lookup
        key = m.lookup key := by
  classical
  cases hlook : m.lookup key with
  | none =>
    rw [lookup_updateListEq_none]
    refine ⟨rfl, ?_⟩
    cases h : holALookup (mapEntries m) key with
    | none => rfl
    | some v =>
      have hmem := holALookup_member (mapEntries m) key v h
      have hlook' := (mem_mapEntries_iff m key v).mp hmem
      rw [hlook] at hlook'
      cases hlook'
  | some v =>
    rw [lookup_updateListEq_some]
    left
    have hmem : (key, v) ∈ mapEntries m := (mem_mapEntries_iff m key v).mpr hlook
    have hnodup : ((mapEntries m).map Prod.fst).Nodup := mapEntries_map_fst_nodup m
    have hnodupRev : (((mapEntries m).reverse).map Prod.fst).Nodup := by
      simpa [List.map_reverse] using List.nodup_reverse.mpr hnodup
    have hmemRev : (key, v) ∈ (mapEntries m).reverse := List.mem_reverse.mpr hmem
    exact holALookup_of_distinct_member (mapEntries m).reverse key v
      ⟨hnodupRev, hmemRev⟩

private theorem exists_updateListEq_of_map {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) :
    ∃ entries : List (α × β), (entries.map Prod.fst).Nodup ∧
      m = (HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq entries := by
  refine ⟨mapEntries m, mapEntries_map_fst_nodup m, ?_⟩
  apply HolFiniteMapExact.ext_lookup
  intro key
  exact (lookup_updateListEq_empty_mapEntries m key).symm

private theorem domain_updateListEq {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (entries : List (α × β)) :
    (m.updateListEq entries).domain =
      m.domain ∪ {key | key ∈ entries.map Prod.fst} := by
  have h := dom_updateListEq m entries
  simpa [HolFiniteMapExact.domain, HolFiniteMapExact.dom] using h

private theorem fupdateListMapLookupGen {α β γ : Type} [DecidableEq α]
    (f : β → γ) (base : α → Option β) (entries : List (α × β)) (key : α) :
    FUPDATE_LIST_HOL (fun x => (base x).map f)
        (entries.map (fun p => (p.1, f p.2))) key =
      (FUPDATE_LIST_HOL base entries key).map f := by
  induction entries generalizing base with
  | nil => simp [FUPDATE_LIST_HOL]
  | cons p rest ih =>
    obtain ⟨entryKey, entryValue⟩ := p
    rw [List.map_cons, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_cons]
    have hbase : FUPDATE_HOL (fun x => (base x).map f) (entryKey, f entryValue) =
        fun x => (FUPDATE_HOL base (entryKey, entryValue) x).map f := by
      funext x
      by_cases hx : x = entryKey
      · simp [FUPDATE_HOL, hx]
      · simp [FUPDATE_HOL, hx]
    rw [hbase]
    exact ih (FUPDATE_HOL base (entryKey, entryValue))

private theorem lookup_updateListEq_mapValues {α β γ : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (f : β → γ) (entries : List (α × β)) (key : α) :
    ((m.map2 (fun p => f p.2)).updateListEq
        (entries.map (fun p => (p.1, f p.2)))).lookup key =
      ((m.updateListEq entries).lookup key).map f := by
  simp only [HolFiniteMapExact.lookup_updateListEq]
  exact fupdateListMapLookupGen f m.lookup entries key

private theorem lookup_updateListEq_mapEntries {α β γ : Type} [DecidableEq α]
    (f : β → γ) (entries : List (α × β)) (key : α) :
    (HolFiniteMapExact.empty.updateListEq
        (entries.map (fun p => (p.1, f p.2)))).lookup key =
      ((HolFiniteMapExact.empty.updateListEq entries).lookup key).map f := by
  have h := lookup_updateListEq_mapValues
    (HolFiniteMapExact.empty : HolFiniteMapExact α β) f entries key
  have hempty : (HolFiniteMapExact.empty : HolFiniteMapExact α β).map2
      (fun p => f p.2) =
      (HolFiniteMapExact.empty : HolFiniteMapExact α γ) := by
    apply HolFiniteMapExact.ext_lookup
    intro k
    simp [HolFiniteMapExact.empty, HolFiniteMapExact.lookup_map2]
  rw [hempty] at h
  exact h

private theorem lookup_updateListEq_constEntries {α β : Type} [DecidableEq α]
    (keys : List α) (v : β) (hnodup : keys.Nodup) (key : α) :
    ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq
        (keys.map (fun k => (k, v)))).lookup key =
      if key ∈ keys then some v else none := by
  classical
  have hkeys : (keys.map (fun k => (k, v))).map Prod.fst = keys :=
    map_fst_map_const v keys
  have hnodupEntries : ((keys.map (fun k => (k, v))).map Prod.fst).Nodup := by
    rw [hkeys]
    exact hnodup
  by_cases hmem : key ∈ keys
  · rw [ite_eq_left hmem]
    apply lookup_updateListEq_eq_of_mem _ _ hnodupEntries
    exact List.mem_map.mpr ⟨key, hmem, rfl⟩
  · rw [ite_eq_right hmem]
    rw [lookup_updateListEq_none]
    refine ⟨rfl, ?_⟩
    cases h : holALookup (keys.map (fun k => (k, v))) key with
    | none => rfl
    | some w =>
      have hm := holALookup_member (keys.map (fun k => (k, v))) key w h
      rw [List.mem_map] at hm
      obtain ⟨k, hk, hpair⟩ := hm
      have hk' : k = key := by
        simpa [hpair] using congrArg Prod.fst hpair
      exact (hmem (by simpa [hk'] using hk)).elim

private theorem tWfs_updateListEq_of_tVarsEmpty
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (entries : List (Nat × InferT))
    (hnodup : (entries.map Prod.fst).Nodup)
    (hdisj : ∀ k ∈ entries.map Prod.fst, k ∉ s.domain)
    (hvars : ∀ p ∈ entries, ∀ y, ¬ tVars p.2 y) :
    tWfs (s.updateListEq entries) := by
  have hpoint : ∀ y x, tVR (s.updateListEq entries) y x ↔ tVR s y x := by
    intro y x
    rw [tVREqn (s.updateListEq entries) x y, tVREqn s x y]
    cases hs : s.lookup x with
    | none =>
      by_cases hin : x ∈ entries.map Prod.fst
      · obtain ⟨v, hmem⟩ := exists_mem_of_mem_fst hin
        have hlook := lookup_updateListEq_eq_of_mem s entries hnodup hmem
        have hv : ¬ tVars v y := hvars (x, v) hmem y
        rw [hlook]
        dsimp only
        simp [hv]
      · have hlook := lookup_updateListEq_not_mem s entries hin
        rw [hlook, hs]
    | some t =>
      have hxdom : x ∈ s.domain := by
        change s.lookup x ≠ none
        simp [hs]
      have hnot : x ∉ entries.map Prod.fst := fun h => hdisj x h hxdom
      have hlook := lookup_updateListEq_not_mem s entries hnot
      rw [hlook, hs]
  have hvr : tVR (s.updateListEq entries) = tVR s := by
    funext y x
    exact propext (hpoint y x)
  rw [tWfsEqn]
  rw [hvr]
  exact (tWfsEqn s).mp hw

private theorem tUnifyUvarFresh
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) {v : Nat} {t : InferT}
    (hnot : v ∉ s.domain)
    (hval : t = .app [] TC_unit ∨ ∃ tvs, t = .varDb tvs) :
    tUnifyModel s (.uvar v) t = some (s.updateEq (v, t)) := by
  have hlook : s.lookup v = none := by
    by_contra hne
    exact hnot (by
      change s.lookup v ≠ none
      exact hne)
  have hwalk1 : tWalk s (.uvar v) = .uvar v := by
    rw [tWalkEqn.1, tVwalkEq s hw v, hlook]
  rcases hval with rfl | ⟨tv, rfl⟩
  · have hwalk2 : tWalk s (.app [] TC_unit) = .app [] TC_unit :=
      tWalkEqn.2.1 s ([] : List InferT) TC_unit
    have ht : tUnifyModel s (.uvar v) (.app [] TC_unit) =
        tExtSCheck s v (.app [] TC_unit) := by
      rw [tUnifyEqn (.uvar v) (.app [] TC_unit) s hw, hwalk1, hwalk2]
    rw [ht, tExtSCheckEqn s v (.app [] TC_unit)]
    have hnoc : ¬ tOc s (.app [] TC_unit) v := ocUnit s v TC_unit hw
    simp [hnoc]
  · have hwalk2 : tWalk s (.varDb tv) = .varDb tv :=
      tWalkEqn.2.2 s tv
    have ht : tUnifyModel s (.uvar v) (.varDb tv) =
        tExtSCheck s v (.varDb tv) := by
      rw [tUnifyEqn (.uvar v) (.varDb tv) s hw, hwalk1, hwalk2]
    rw [ht, tExtSCheckEqn s v (.varDb tv)]
    have hnoc : ¬ tOc s (.varDb tv) v := ocTvarDb s v tv hw
    simp [hnoc]

private theorem generaliseCompleteLemma2
    (s : HolFiniteMapExact Nat InferT) (ts : List (Nat × InferT))
    (hw : tWfs s)
    (hnodup : (ts.map Prod.fst).Nodup)
    (hvals : ∀ p ∈ ts, p.2 = .app [] TC_unit ∨ ∃ tvs, p.2 = .varDb tvs)
    (hdisj : ∀ p ∈ ts, p.1 ∉ s.domain) :
    pureAddConstraints s (ts.map (fun p => (InferT.uvar p.1, p.2)))
      (s.updateListEq ts) := by
  induction ts generalizing s with
  | nil =>
    rw [List.map_nil, HolFiniteMapExact.updateListEq_nil]
    simp [pureAddConstraints]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [List.map_cons] at hnodup
    obtain ⟨hknot, hnodupRest⟩ := List.nodup_cons.mp hnodup
    have hdisjRest : ∀ q ∈ rest, q.1 ∉ s.domain := by
      intro q hq
      exact fun h => hdisj q (by simp [hq]) h
    have hval := hvals (k, t) (by simp)
    have hknotdom : k ∉ s.domain := hdisj (k, t) (by simp)
    have huni : tUnifyModel s (.uvar k) t = some (s.updateEq (k, t)) :=
      tUnifyUvarFresh s hw hknotdom hval
    have hws' : tWfs (s.updateEq (k, t)) :=
      tUnifyWfs s (.uvar k) t (s.updateEq (k, t)) ⟨hw, huni⟩
    have hdisjRest' : ∀ q ∈ rest, q.1 ∉ (s.updateEq (k, t)).domain := by
      intro q hq
      rw [domain_updateEq]
      intro hmem
      rcases Set.mem_insert_iff.mp hmem with heq | hmemold
      · have hrestmem : q.1 ∈ rest.map Prod.fst :=
          List.mem_map.mpr ⟨q, hq, rfl⟩
        exact hknot (by simpa [heq] using hrestmem)
      · exact hdisjRest q hq hmemold
    have hvalsRest : ∀ q ∈ rest,
        q.2 = .app [] TC_unit ∨ ∃ tvs, q.2 = .varDb tvs :=
      fun q hq => hvals q (by simp [hq])
    have hrec := ih (s.updateEq (k, t)) hws' hnodupRest hvalsRest hdisjRest'
    rw [updateListEq_cons]
    simp only [List.map_cons, pureAddConstraints]
    exact ⟨s.updateEq (k, t), huni, hrec⟩

private theorem lookup_empty_updateListEq_of_mem {α β : Type} [DecidableEq α]
    (entries : List (α × β)) (hnodup : (entries.map Prod.fst).Nodup)
    {k : α} {v : β} (hmem : (k, v) ∈ entries) :
    ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq entries).lookup k =
      some v :=
  lookup_updateListEq_eq_of_mem _ entries hnodup hmem

private theorem lookup_updateListEq_map_varDb_not_mem
    (s : HolFiniteMapExact Nat InferT) (ts : List (Nat × Nat)) {x : Nat}
    (hnot : x ∉ ts.map Prod.fst) :
    (s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2)))).lookup x =
      s.lookup x := by
  apply lookup_updateListEq_not_mem
  simpa using hnot

private theorem generaliseCompleteLemma4
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ (n : Nat) (ts : List (Nat × Nat)),
      tWfs (s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2)))) →
      (ts.map Prod.fst).Nodup →
      (∀ k ∈ ts.map Prod.fst, k ∉ s.domain) →
      inferSubstVar (HolFiniteMapExact.empty.updateListEq ts) (tVwalk s n) =
        tVwalk (s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2)))) n := by
  intro n ts hw1 hnodup hdisj
  set m : HolFiniteMapExact Nat Nat := HolFiniteMapExact.empty.updateListEq ts with hm
  set s1 : HolFiniteMapExact Nat InferT :=
    s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2))) with hs1
  refine tVwalkInd s hw (fun n => inferSubstVar m (tVwalk s n) = tVwalk s1 n) ?_ n
  intro v ih
  rw [tVwalkEq s hw v, tVwalkEq s1 hw1 v]
  cases hs : s.lookup v with
  | none =>
    by_cases hin : v ∈ ts.map Prod.fst
    · obtain ⟨pv, hp⟩ := exists_mem_of_mem_fst hin
      have hmlook : m.lookup v = some pv :=
        lookup_empty_updateListEq_of_mem ts hnodup hp
      have hs1look : s1.lookup v = some (InferT.varDb pv) := by
        apply lookup_updateListEq_eq_of_mem s _ ?_ ?_
        · rw [map_fst_map_keep (fun p : Nat × Nat => InferT.varDb p.2) ts]
          exact hnodup
        · exact List.mem_map.mpr ⟨(v, pv), hp, rfl⟩
      rw [hs1look]
      dsimp only
      simp only [inferSubstVar, hmlook]
    · have hmlook : m.lookup v = none :=
        lookup_empty_updateListEq_of_not_mem ts hin
      have hs1look : s1.lookup v = s.lookup v := by
        rw [hs1]
        exact lookup_updateListEq_map_varDb_not_mem s ts hin
      rw [hs1look, hs]
      dsimp only
      simp only [inferSubstVar, hmlook]
  | some t =>
    have hdom : v ∈ s.domain := by
      change s.lookup v ≠ none
      simp [hs]
    have hnotin : v ∉ ts.map Prod.fst := fun h => hdisj v h hdom
    have hs1look : s1.lookup v = s.lookup v := by
      rw [hs1]
      exact lookup_updateListEq_map_varDb_not_mem s ts hnotin
    rw [hs1look, hs]
    cases t with
    | uvar u =>
      have hiu := ih (.uvar u) u ⟨hs, rfl⟩
      simpa using hiu
    | varDb k => simp [inferSubstVar]
    | app ts' tc => simp [inferSubstVar]

private theorem tVwalk_updateListEq_eq
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (entries : List (Nat × InferT))
    (hw1 : tWfs (s.updateListEq entries))
    (hdisj : ∀ k ∈ entries.map Prod.fst, k ∉ s.domain)
    (n : Nat) (hnot : ∀ n', tVwalk s n ≠ .uvar n') :
    tVwalk (s.updateListEq entries) n = tVwalk s n := by
  refine tVwalkInd s hw
    (fun m => (∀ n', tVwalk s m ≠ .uvar n') →
      tVwalk (s.updateListEq entries) m = tVwalk s m)
    ?_ n hnot
  intro m ih hm
  rw [tVwalkEq s hw m, tVwalkEq (s.updateListEq entries) hw1 m]
  cases hs : s.lookup m with
  | none =>
    have huv : tVwalk s m = .uvar m := by rw [tVwalkEq s hw m, hs]
    exact absurd huv (hm m)
  | some t =>
    have hdom : m ∈ s.domain := by
      change s.lookup m ≠ none
      simp [hs]
    have hnotin : m ∉ entries.map Prod.fst := fun h => hdisj m h hdom
    have hlook : (s.updateListEq entries).lookup m = s.lookup m :=
      lookup_updateListEq_not_mem s entries hnotin
    rw [hlook, hs]
    cases t with
    | uvar u =>
      have hnot' : ∀ n', tVwalk s u ≠ .uvar n' := by
        intro n' hu
        have hvm : tVwalk s m = .uvar n' := by
          rw [tVwalkEq s hw m, hs]
          simpa using hu
        exact hm n' hvm
      have hiu := ih (.uvar u) u ⟨hs, rfl⟩ hnot'
      simpa using hiu
    | varDb k => simp
    | app ts tc => simp

private theorem tWalkstar_updateListEq_of_noVars
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (entries : List (Nat × InferT))
    (hw1 : tWfs (s.updateListEq entries))
    (hdisj : ∀ k ∈ entries.map Prod.fst, k ∉ s.domain)
    (t : InferT) (hvars : ∀ x, ¬ tVars (tWalkstar s t) x) :
    tWalkstar (s.updateListEq entries) t = tWalkstar s t := by
  refine tWalkstarInd s hw
    (fun t => (∀ x, ¬ tVars (tWalkstar s t) x) →
      tWalkstar (s.updateListEq entries) t = tWalkstar s t) ?_ t hvars
  intro u ih huvars
  cases u with
  | varDb n =>
    rw [walkstarEqn (s.updateListEq entries) hw1, tWalkEqn.2.2]
    rw [walkstarEqn s hw, tWalkEqn.2.2]
  | app ts tc =>
    rw [walkstarEqn (s.updateListEq entries) hw1, tWalkEqn.2.1]
    rw [walkstarEqn s hw, tWalkEqn.2.1]
    dsimp only
    congr 1
    apply List.map_congr_left
    intro a ha
    apply ih ts tc a ⟨tWalkEqn.2.1 s ts tc, ha⟩
    intro x hx
    apply huvars x
    have hveq : tWalkstar s (.app ts tc) = .app (ts.map (tWalkstar s)) tc := by
      rw [walkstarEqn s hw, tWalkEqn.2.1]
    rw [hveq]
    change x ∈ Set.ofPred (tVars (.app (ts.map (tWalkstar s)) tc))
    rw [tVarsEqn.2.1 (ts.map (tWalkstar s)) tc]
    exact Set.mem_sUnion.mpr ⟨Set.ofPred (tVars (tWalkstar s a)),
      Set.mem_image_of_mem (fun z => Set.ofPred (tVars z))
        (by simpa using List.mem_map.mpr ⟨a, ha, rfl⟩),
      show x ∈ Set.ofPred (tVars (tWalkstar s a)) from hx⟩
  | uvar n =>
    have hnot : ∀ n', tVwalk s n ≠ .uvar n' := by
      intro n' hv
      apply huvars n'
      change n' ∈ Set.ofPred (tVars (tWalkstar s (.uvar n)))
      rw [walkstarEqn s hw, tWalkEqn.1, hv, tVarsEqn.2.2 n']
      exact Set.mem_singleton n'
    have hwalk := tVwalk_updateListEq_eq s hw entries hw1 hdisj n hnot
    rw [walkstarEqn (s.updateListEq entries) hw1, tWalkEqn.1]
    rw [walkstarEqn s hw, tWalkEqn.1, hwalk]
    cases hv : tVwalk s n with
    | varDb k => dsimp only
    | uvar u => exact absurd hv (hnot u)
    | app ts tc =>
      dsimp only
      congr 1
      apply List.map_congr_left
      intro a ha
      apply ih ts tc a ⟨by rw [tWalkEqn.1, hv], ha⟩
      intro x hx
      apply huvars x
      change x ∈ Set.ofPred (tVars (tWalkstar s (.uvar n)))
      rw [walkstarEqn s hw, tWalkEqn.1, hv, tVarsEqn.2.1 (ts.map (tWalkstar s)) tc]
      exact Set.mem_sUnion.mpr ⟨Set.ofPred (tVars (tWalkstar s a)),
        Set.mem_image_of_mem (fun z => Set.ofPred (tVars z))
          (by simpa using List.mem_map.mpr ⟨a, ha, rfl⟩),
        show x ∈ Set.ofPred (tVars (tWalkstar s a)) from hx⟩

private theorem generaliseCompleteLemma5
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ (t : InferT) (ts : List (Nat × Nat)),
      tWfs (s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2)))) →
      (ts.map Prod.fst).Nodup →
      (∀ k ∈ ts.map Prod.fst, k ∉ s.domain) →
      inferSubst (HolFiniteMapExact.empty.updateListEq ts) (tWalkstar s t) =
        tWalkstar (s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2)))) t := by
  intro t ts hw1 hnodup hdisj
  set m : HolFiniteMapExact Nat Nat := HolFiniteMapExact.empty.updateListEq ts with hm
  set s1 : HolFiniteMapExact Nat InferT :=
    s.updateListEq (ts.map (fun p => (p.1, InferT.varDb p.2))) with hs1
  refine tWalkstarInd s hw
    (fun t => inferSubst m (tWalkstar s t) = tWalkstar s1 t) ?_ t
  intro t ih
  cases t with
  | varDb n =>
    rw [walkstarEqn s hw, tWalkEqn.2.2]
    rw [walkstarEqn s1 hw1, tWalkEqn.2.2]
    dsimp only
    simp [inferSubst]
  | app xs tc =>
    rw [walkstarEqn s hw, tWalkEqn.2.1]
    rw [walkstarEqn s1 hw1, tWalkEqn.2.1]
    dsimp only
    simp only [inferSubst, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih xs tc a ⟨tWalkEqn.2.1 s xs tc, ha⟩
  | uvar n =>
    have hlem4 := generaliseCompleteLemma4 s hw n ts hw1 hnodup hdisj
    rw [walkstarEqn s hw, tWalkEqn.1]
    rw [walkstarEqn s1 hw1, tWalkEqn.1, ← hlem4]
    cases hv : tVwalk s n with
    | uvar u =>
      unfold inferSubst inferSubstVar
      dsimp only
      rw [← hm]
      cases hm_look : m.lookup u with
      | none => rfl
      | some tv => rfl
    | varDb k =>
      dsimp only
      simp [inferSubst, inferSubstVar]
    | app ts' tc =>
      dsimp only
      simp only [inferSubstVar, inferSubst, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih ts' tc a ⟨by rw [tWalkEqn.1, hv], ha⟩

private theorem generaliseCompleteLemma (tvs : Nat) (ts : List (Nat × Nat))
    (hbound : ∀ uv, (HolFiniteMapExact.empty.updateListEq ts).lookup uv ≠ none →
      ∃ tv, (HolFiniteMapExact.empty.updateListEq ts).lookup uv = some tv ∧ tv < tvs) :
    ∀ uv, (HolFiniteMapExact.empty.updateListEq
        (ts.map (fun p => (p.1, InferT.varDb p.2)))).lookup uv ≠ none →
      ∃ tv, (HolFiniteMapExact.empty.updateListEq
        (ts.map (fun p => (p.1, InferT.varDb p.2)))).lookup uv =
          some (InferT.varDb tv) ∧ tv < tvs := by
  intro uv huv
  have hmap := lookup_updateListEq_mapEntries (fun tv : Nat => InferT.varDb tv) ts uv
  have horig : (HolFiniteMapExact.empty.updateListEq ts).lookup uv ≠ none := by
    intro hnone
    apply huv
    rw [hmap, hnone]
    rfl
  obtain ⟨tv, hlook, hlt⟩ := hbound uv horig
  refine ⟨tv, ?_, hlt⟩
  rw [hmap, hlook]
  rfl

private theorem checkT_widen_and_membership
    {t : InferT} {tvs n nextUvar : Nat}
    (s2 : HolFiniteMapExact Nat InferT)
    (hsub : ∀ k, k < nextUvar → k ∈ s2.domain)
    (h : checkT 0 (fun k => k < nextUvar) t) :
    checkT (tvs + n) (fun k => False ∨ k ∈ s2.domain) t := by
  have h1 := checkTMore2.1 t 0 (fun k => k < nextUvar) h (tvs + n)
  have h2 : checkT (tvs + n) (fun k => k < nextUvar) t := by
    simpa using h1
  exact checkTMore5.1 t (fun k => k < nextUvar) (tvs + n) h2
    (fun k => False ∨ k ∈ s2.domain) (fun v hv => Or.inr (hsub v hv))

private theorem lookup_updateListEq_cases {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (entries : List (α × β))
    (hnodup : (entries.map Prod.fst).Nodup)
    {key : α} {value : β}
    (h : (m.updateListEq entries).lookup key = some value) :
    (∃ p ∈ entries, p.1 = key ∧ p.2 = value) ∨ m.lookup key = some value := by
  by_cases hin : key ∈ entries.map Prod.fst
  · left
    obtain ⟨v0, hmem⟩ := exists_mem_of_mem_fst hin
    have hlook := lookup_updateListEq_eq_of_mem m entries hnodup hmem
    rw [hlook] at h
    injection h with hv
    exact ⟨(key, v0), hmem, rfl, hv⟩
  · right
    have hlook := lookup_updateListEq_not_mem m entries hin
    rw [hlook] at h
    exact h

/-- Original `generalise_complete` (`inferPropsScript.sml:2662`): normalizing
    a checked list and generalizing over the empty map completes to a
    well-formed substitution that contains every variable below the counter,
    preserves the type-identifier invariant, and maps every original type to
    its normal form under the final substitution. The HOL free variable `tids`
    is bound universally. The constraint-completion relation uses `tUnifyModel`
    and `tWalkstar`, equal to HOL's definitions for well-formed substitutions
    only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean
    makes a choice. The theorem carries the tWfs s premise.
Length note: HOL is 213 lines from the Theorem line through QED (2662-2874);
the Lean file totals 1019 lines including private helpers for the finite-map
list representation, the two local substitution/vwalk/walkstar extension
lemmas, the two generalization lemmas, witnesses and the final proof (4.8x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_complete"
  (fmap_as_finite_support_parameters := [s, sImpl])
  (fmap_as_finite_support_existentials := [lastSub])]
theorem generaliseComplete :
    ∀ (n : Nat) (s : HolFiniteMapExact Nat InferT) (l : List InferT)
      (tvs : Nat) (sImpl : HolFiniteMapExact Nat Nat) (ts : List InferT)
      (nextUvar : Nat) (tids : Nat → Prop),
      (generaliseListMap 0 n HolFiniteMapExact.empty (l.map (tWalkstar s)) =
          (tvs, sImpl, ts) ∧
        tWfs s ∧ checkS 0 (fun k => k < nextUvar) s ∧
        ∀ t ∈ l, checkT 0 (fun k => k < nextUvar) t) →
      ∃ (ec1 : List (InferT × InferT)),
        ∃ (lastSub : HolFiniteMapExact Nat InferT),
        ts = l.map (tWalkstar lastSub) ∧
        tWfs lastSub ∧
        subCompletion (tvs + n) nextUvar s ec1 lastSub ∧
        (tids TC_unit ∧ infSetTidsSubst tids s → infSetTidsSubst tids lastSub) := by
  intro n s l tvs s' ts nextUvar tids hprem
  obtain ⟨hgen, hw, hcs, hevery⟩ := hprem
  obtain ⟨hsdom, hsrange, hsnovars, hstypes⟩ :=
    generaliseSubstEmpty n (l.map (tWalkstar s)) tvs s' ts hgen
  obtain ⟨tsAlist, hnodupAlist, hs'_eq⟩ := exists_updateListEq_of_map s'
  let unconstrained : Set Nat :=
    {k | k < nextUvar ∧ k ∉ s.domain ∧ k ∉ s'.domain}
  have hfin : unconstrained.Finite :=
    (Set.finite_lt_nat nextUvar).subset (fun k hk => hk.1)
  let keys2 : List Nat := hfin.toFinset.toList
  have hnodupKeys2 : keys2.Nodup := Finset.nodup_toList _
  let ts2 : List (Nat × InferT) :=
    keys2.map (fun k => (k, InferT.app [] TC_unit))
  have hnodup2 : (ts2.map Prod.fst).Nodup := by
    change ((keys2.map (fun k => (k, InferT.app [] TC_unit))).map Prod.fst).Nodup
    rw [map_fst_map_const]
    exact hnodupKeys2
  have hts2_vals : ∀ p ∈ ts2, p.2 = InferT.app [] TC_unit := by
    intro p hp
    dsimp only [ts2] at hp
    simp only [List.mem_map] at hp
    obtain ⟨k, _, rfl⟩ := hp
    rfl
  have hts2_keys : ∀ k ∈ ts2.map Prod.fst, k ∈ unconstrained := by
    intro k hk
    have hk2 : k ∈ keys2 := by
      simpa [ts2] using hk
    have hmem : k ∈ hfin.toFinset := (Finset.mem_toList).mp hk2
    exact hfin.mem_toFinset.mp hmem
  have hdomAlist : s'.domain = {k | k ∈ tsAlist.map Prod.fst} := by
    rw [hs'_eq, domain_updateListEq]
    ext k
    simp [HolFiniteMapExact.domain]
  have hdisj_s_alist : ∀ k ∈ tsAlist.map Prod.fst, k ∉ s.domain := by
    intro k hk hkdom
    have hk_s' : k ∈ s'.domain := by
      rw [hdomAlist]
      exact hk
    have hk_walk : ∃ t ∈ l.map (tWalkstar s), tVars t k := by
      change k ∈ {v | ∃ t ∈ l.map (tWalkstar s), tVars t v}
      rw [← hsdom]
      exact hk_s'
    obtain ⟨t, ht, htk⟩ := hk_walk
    rw [List.mem_map] at ht
    obtain ⟨e, _, rfl⟩ := ht
    exact tWalkstarVarsNotin s hw e k htk hkdom
  have hdisj_s_ts2 : ∀ k ∈ ts2.map Prod.fst, k ∉ s.domain := by
    intro k hk
    exact (hts2_keys k hk).2.1
  have hdisj_s'_ts2 : ∀ k ∈ ts2.map Prod.fst, k ∉ s'.domain := by
    intro k hk
    exact (hts2_keys k hk).2.2
  let mapEntries1 : List (Nat × InferT) :=
    tsAlist.map (fun p => (p.1, InferT.varDb p.2))
  let s1 : HolFiniteMapExact Nat InferT := s.updateListEq mapEntries1
  let lastSub : HolFiniteMapExact Nat InferT := s1.updateListEq ts2
  let ec1 : List (InferT × InferT) :=
    (tsAlist.map (fun p => (InferT.uvar p.1, InferT.varDb p.2))) ++
    (ts2.map (fun p => (InferT.uvar p.1, p.2)))
  let entriesAll : List (Nat × InferT) := mapEntries1 ++ ts2
  have hs1_dom : s1.domain = s.domain ∪ s'.domain := by
    dsimp only [s1]
    rw [domain_updateListEq, hdomAlist]
    congr 1
    ext k
    simp [mapEntries1]
  have hdisj_s1_ts2 : ∀ k ∈ ts2.map Prod.fst, k ∉ s1.domain := by
    intro k hk hk1
    rw [hs1_dom] at hk1
    rcases hk1 with hks | hks'
    · exact hdisj_s_ts2 k hk hks
    · exact hdisj_s'_ts2 k hk hks'
  have hnodupMapAlist : (mapEntries1.map Prod.fst).Nodup := by
    change ((tsAlist.map (fun p => (p.1, InferT.varDb p.2))).map Prod.fst).Nodup
    rw [map_fst_map_keep (fun p : Nat × Nat => InferT.varDb p.2) tsAlist]
    exact hnodupAlist
  have h_TWfs_s1 : tWfs s1 := by
    dsimp only [s1]
    apply tWfs_updateListEq_of_tVarsEmpty s hw mapEntries1 hnodupMapAlist ?_ ?_
    · intro k hk
      dsimp only [mapEntries1] at hk
      rw [map_fst_map_keep (fun p : Nat × Nat => InferT.varDb p.2) tsAlist] at hk
      exact hdisj_s_alist k hk
    · intro p hp y
      dsimp only [mapEntries1] at hp
      simp only [List.mem_map] at hp
      obtain ⟨q, _, rfl⟩ := hp
      exact notTVarsVarDb q.2 y
  have h_TWfs_last : tWfs lastSub := by
    dsimp only [lastSub]
    apply tWfs_updateListEq_of_tVarsEmpty s1 h_TWfs_s1 ts2 hnodup2 hdisj_s1_ts2 ?_
    intro p hp y
    rw [hts2_vals p hp]
    exact notTVarsAppNil TC_unit y
  have hnodupAppend : (entriesAll.map Prod.fst).Nodup := by
    change ((mapEntries1 ++ ts2).map Prod.fst).Nodup
    rw [List.map_append]
    apply List.nodup_append.mpr
    refine ⟨hnodupMapAlist, hnodup2, ?_⟩
    intro a ha b hb hab
    have ha' : a ∈ tsAlist.map Prod.fst := by
      have ha2 := ha
      dsimp only [mapEntries1] at ha2
      rw [map_fst_map_keep (fun p : Nat × Nat => InferT.varDb p.2) tsAlist] at ha2
      exact ha2
    have haS : a ∈ s'.domain := by
      rw [hdomAlist]
      exact ha'
    have hbnot : b ∉ s'.domain := hdisj_s'_ts2 b hb
    exact hbnot (hab ▸ haS)
  have hdisjAll : ∀ p ∈ entriesAll, p.1 ∉ s.domain := by
    intro p hp
    dsimp only [entriesAll] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · dsimp only [mapEntries1] at hp1
      simp only [List.mem_map] at hp1
      obtain ⟨q, hq, rfl⟩ := hp1
      exact hdisj_s_alist q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
    · exact hdisj_s_ts2 p.1 (List.mem_map.mpr ⟨p, hp2, rfl⟩)
  have hvalsAll : ∀ p ∈ entriesAll,
      p.2 = InferT.app [] TC_unit ∨ ∃ tvs, p.2 = InferT.varDb tvs := by
    intro p hp
    dsimp only [entriesAll] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · dsimp only [mapEntries1] at hp1
      simp only [List.mem_map] at hp1
      obtain ⟨q, _, rfl⟩ := hp1
      exact Or.inr ⟨q.2, rfl⟩
    · exact Or.inl (hts2_vals p hp2)
  have h_pure : pureAddConstraints s ec1 lastSub := by
    have hmapped : entriesAll.map (fun p => (InferT.uvar p.1, p.2)) = ec1 := by
      simp only [ec1, entriesAll, mapEntries1, List.map_append, List.map_map]
      rfl
    have hlastEq : lastSub = s.updateListEq entriesAll := by
      simp only [lastSub, s1, entriesAll, mapEntries1,
        HolFiniteMapExact.updateListEq_append]
    rw [← hmapped, hlastEq]
    exact generaliseCompleteLemma2 s entriesAll hw hnodupAppend hvalsAll hdisjAll
  have h_dom_subset : ∀ k, k < nextUvar → k ∈ lastSub.domain := by
    intro k hk
    change lastSub.lookup k ≠ none
    by_cases hks : k ∈ s.domain
    · have hk1 : k ∈ s1.domain := by
        rw [hs1_dom]
        exact Or.inl hks
      have hnot2 : k ∉ ts2.map Prod.fst := fun h => hdisj_s1_ts2 k h hk1
      have hlook1 : s1.lookup k ≠ none := hk1
      have hlook2 : lastSub.lookup k = s1.lookup k := by
        dsimp only [lastSub]
        exact lookup_updateListEq_not_mem s1 ts2 hnot2
      rw [hlook2]
      exact hlook1
    · by_cases hks' : k ∈ s'.domain
      · have hks'_keys : k ∈ tsAlist.map Prod.fst := by
          have hmem := hks'
          rw [hdomAlist] at hmem
          exact hmem
        obtain ⟨qv, hq'⟩ := exists_mem_of_mem_fst hks'_keys
        have hmemMapped : (k, InferT.varDb qv) ∈ mapEntries1 := by
          dsimp only [mapEntries1]
          simp only [List.mem_map]
          exact ⟨(k, qv), hq', rfl⟩
        have hs1look : s1.lookup k = some (InferT.varDb qv) := by
          dsimp only [s1]
          exact lookup_updateListEq_eq_of_mem s mapEntries1 hnodupMapAlist hmemMapped
        have hnot2 : k ∉ ts2.map Prod.fst := fun h => hdisj_s'_ts2 k h hks'
        have hlastLook : lastSub.lookup k = s1.lookup k := by
          dsimp only [lastSub]
          exact lookup_updateListEq_not_mem s1 ts2 hnot2
        rw [hlastLook, hs1look]
        simp
      · have hkU : k ∈ unconstrained := ⟨hk, hks, hks'⟩
        have hk_keys2 : k ∈ keys2 :=
          (Finset.mem_toList).mpr (hfin.mem_toFinset.mpr hkU)
        have hkTs2 : k ∈ ts2.map Prod.fst := by
          change k ∈ (keys2.map (fun k => (k, InferT.app [] TC_unit))).map Prod.fst
          rw [map_fst_map_const]
          exact hk_keys2
        obtain ⟨v, hmem⟩ := exists_mem_of_mem_fst hkTs2
        have hlastLook : lastSub.lookup k = some v := by
          dsimp only [lastSub]
          exact lookup_updateListEq_eq_of_mem s1 ts2 hnodup2 hmem
        rw [hlastLook]
        simp
  have h_sub : subCompletion (tvs + n) nextUvar s ec1 lastSub := by
    refine ⟨h_pure, ?_, ?_⟩
    · intro k hk
      exact h_dom_subset k hk
    · intro uv huv
      have hbound : uv ∈ lastSub.domain := huv
      have h_t : checkT (tvs + n) (fun v => False ∨ v ∈ lastSub.domain) (.uvar uv) := by
        rw [checkT_uvar]
        exact Or.inr hbound
      have h_s : checkS (tvs + n) (fun v => False ∨ v ∈ lastSub.domain) lastSub := by
        intro x hx
        cases hlook : lastSub.lookup x with
        | none => exact (hx hlook).elim
        | some value =>
          simp only [Option.getD_some]
          rcases lookup_updateListEq_cases s1 ts2 hnodup2 hlook with
            ⟨p, hp, hp1, hp2⟩ | hs1look
          · have hval := hts2_vals p hp
            rw [← hp2, hval, checkT_app, checkTList_nil]
            trivial
          · rcases lookup_updateListEq_cases s mapEntries1 hnodupMapAlist hs1look with
              ⟨q, hq, hq1, hq2⟩ | hsbase
            · have hmapq : ∃ r ∈ tsAlist, q = (r.1, InferT.varDb r.2) := by
                dsimp only [mapEntries1] at hq
                simp only [List.mem_map] at hq
                obtain ⟨r, hr, rfl⟩ := hq
                exact ⟨r, hr, rfl⟩
              obtain ⟨r, hr, hqr⟩ := hmapq
              rcases r with ⟨rk, rv⟩
              have hval : value = InferT.varDb rv := by
                rw [← hq2, hqr]
              have hrx : rk = x := by
                have := hq1
                rw [hqr] at this
                simpa using this
              have hmemAlist : (x, rv) ∈ tsAlist := by
                rw [← hrx]
                exact hr
              have hxAlist : x ∈ tsAlist.map Prod.fst :=
                List.mem_map.mpr ⟨(x, rv), hmemAlist, rfl⟩
              have hxS' : x ∈ s'.domain := by
                rw [hdomAlist]
                exact hxAlist
              obtain ⟨tv, hs'look, hlt⟩ := hsrange x hxS'
              have hs'look' : s'.lookup x = some rv := by
                rw [hs'_eq]
                exact lookup_updateListEq_eq_of_mem HolFiniteMapExact.empty
                  tsAlist hnodupAlist hmemAlist
              rw [hs'look'] at hs'look
              injection hs'look with htv
              have hlt' : rv < tvs + n := by
                rw [htv]
                exact hlt
              rw [hval, checkT_varDb]
              exact hlt'
            · have hsc : checkT 0 (fun k => k < nextUvar) value := by
                have hc := hcs x (by
                  rw [hsbase]
                  simp)
                simpa [hsbase] using hc
              exact checkT_widen_and_membership lastSub h_dom_subset hsc
      exact tWalkstarCheck lastSub (.uvar uv) (tvs + n) (fun _ => False)
        ⟨h_TWfs_last, h_s, h_t⟩
  have h_tids : (tids TC_unit ∧ infSetTidsSubst tids s) →
      infSetTidsSubst tids lastSub := by
    rintro ⟨htc, hsubst⟩ t ⟨x, hx⟩
    intro id hid
    rcases lookup_updateListEq_cases s1 ts2 hnodup2 hx with
      ⟨p, hp, hp1, hp2⟩ | hs1look
    · have htapp : t = InferT.app [] TC_unit := by
        rw [← hp2, hts2_vals p hp]
      rw [htapp] at hid
      have hidEq : id = TC_unit := by
        simpa [infSetTids, infSetTidsList] using hid
      rw [hidEq]
      exact htc
    · rcases lookup_updateListEq_cases s mapEntries1 hnodupMapAlist hs1look with
        ⟨q, hq, hq1, hq2⟩ | hsbase
      · dsimp only [mapEntries1] at hq
        simp only [List.mem_map] at hq
        obtain ⟨r, _, rfl⟩ := hq
        have htv : t = InferT.varDb r.2 := by
          rw [← hq2]
        rw [htv] at hid
        simp [infSetTids] at hid
      · exact hsubst t ⟨x, hsbase⟩ id hid
  have h_types : ts = l.map (tWalkstar lastSub) := by
    rw [hstypes, List.map_map]
    apply List.map_congr_left
    intro e he
    have hlem5 := generaliseCompleteLemma5 s hw e tsAlist h_TWfs_s1 hnodupAlist
      hdisj_s_alist
    rw [← hs'_eq] at hlem5
    have hmemTypes : inferSubst s' (tWalkstar s e) ∈ ts := by
      rw [hstypes]
      exact List.mem_map.mpr ⟨tWalkstar s e,
        List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
    have hvarsSubst : ∀ x, ¬ tVars (inferSubst s' (tWalkstar s e)) x := by
      intro x hx
      have hmemSet : x ∈ {v | ∃ u ∈ ts, tVars u v} :=
        ⟨inferSubst s' (tWalkstar s e), hmemTypes, hx⟩
      rw [hsnovars] at hmemSet
      exact hmemSet
    have hvarsS1 : ∀ x, ¬ tVars (tWalkstar s1 e) x := by
      intro x hx
      apply hvarsSubst x
      rw [hlem5]
      exact hx
    have hext : tWalkstar lastSub e = tWalkstar s1 e := by
      dsimp only [lastSub]
      exact tWalkstar_updateListEq_of_noVars s1 h_TWfs_s1 ts2 h_TWfs_last
        hdisj_s1_ts2 e hvarsS1
    exact hlem5.trans hext.symm
  refine ⟨ec1, lastSub, h_types, h_TWfs_last, h_sub, h_tids⟩

/-- Canonical-map parameter roundtrip for `generaliseComplete`'s `s`. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseComplete_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map parameter roundtrip for `generaliseComplete`'s `sImpl`. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseComplete_sImpl
    (sImpl : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sImpl)).lookup key =
        sImpl.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sImpl)).finiteSupport =
        sImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sImpl) = sImpl := by
  cases sImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map existential roundtrip for `generaliseComplete`'s `lastSub`. -/
theorem holFmapAsFiniteSupportExistentialWitness_generaliseComplete_lastSub
    (lastSub : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad lastSub)).lookup =
        lastSub.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad lastSub)).finiteSupport =
        lastSub.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad lastSub) = lastSub := by
  cases lastSub
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical empty-map witness for `generaliseCompleteLemmaHOL`. -/
theorem holFmapAsFiniteSupportEmptyWitness_generaliseCompleteLemmaHOL
    {α β : Type} (key : α) :
    (HolFiniteMapExact.empty : HolFiniteMapExact α β).lookup key =
      (fun _ : α => (none : Option β)) key := rfl

/-- Original local `generalise_complete_lemma` (`inferPropsScript.sml:2334`):
the empty-map bound on generalized variables survives replacing each value by
its de Bruijn variable. The variable table uses the canonical empty carrier and
FAPPLY is holFapply. The Lean rendering adds the [DecidableEq α] instance
required by the reviewed finite-map updateListEq carrier. Length note: HOL is 13
lines from the Theorem line through QED, Lean is 47 lines (about 3.6x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_complete_lemma"
  (fmap_as_finite_support_empty)]
theorem generaliseCompleteLemmaHOL {α : Type} [DecidableEq α]
    (tvs : Nat) (ts : List (α × Nat)) :
    (∀ uv : α, uv ∈ ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).domain →
      ∃ tv : Nat,
        holFapply ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts) uv = tv ∧
          tv < tvs) →
    ∀ uv : α, uv ∈ ((HolFiniteMapExact.empty : HolFiniteMapExact α InferT).updateListEq
        (ts.map (fun p => (p.1, InferT.varDb p.2)))).domain →
      ∃ tv : Nat,
        holFapply ((HolFiniteMapExact.empty : HolFiniteMapExact α InferT).updateListEq
          (ts.map (fun p => (p.1, InferT.varDb p.2)))) uv = InferT.varDb tv ∧ tv < tvs := by
  intro hbound uv huv
  have huvNe : ((HolFiniteMapExact.empty : HolFiniteMapExact α InferT).updateListEq
      (ts.map (fun p => (p.1, InferT.varDb p.2)))).lookup uv ≠ none := by
    simpa [HolFiniteMapExact.domain] using huv
  have hboundNe : ∀ uv : α,
      ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).lookup uv ≠ none →
      ∃ tv : Nat,
        ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).lookup uv =
          some tv ∧ tv < tvs := by
    intro x hx
    have hxDom : x ∈
        ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).domain := by
      simpa [HolFiniteMapExact.domain] using hx
    obtain ⟨tv, happly, hlt⟩ := hbound x hxDom
    have hlook : ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).lookup x =
        some tv := by
      cases h : ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).lookup x with
      | none => exact absurd h hx
      | some v =>
        have hv : holFapply
            ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts) x = v :=
          holFapply_of_lookup h
        rw [hv] at happly
        exact congrArg some happly
    exact ⟨tv, hlook, hlt⟩
  have hmap := lookup_updateListEq_mapEntries (fun tv : Nat => InferT.varDb tv) ts uv
  have horigNe : ((HolFiniteMapExact.empty : HolFiniteMapExact α Nat).updateListEq ts).lookup
      uv ≠ none := by
    intro hnone
    apply huvNe
    rw [hmap, hnone]
    rfl
  obtain ⟨tv, hlook, hlt⟩ := hboundNe uv horigNe
  rw [hlook] at hmap
  simp only [Option.map_some] at hmap
  exact ⟨tv, holFapply_of_lookup hmap, hlt⟩

/-- Canonical-map parameter roundtrip for `generaliseCompleteLemma2HOL`'s `s`. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseCompleteLemma2HOL_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original local `generalise_complete_lemma2` (`inferPropsScript.sml:2348`):
fresh variables with unit or de Bruijn values complete against the extended map.
The constraint relation uses tUnifyModel and tWalkstar, equal to HOL's definitions
for well-formed substitutions only. This theorem carries HOL's t_wfs s premise.
Length note: HOL is 31 lines from the Theorem line through QED, Lean is 19 lines
for the wrapper plus the 41-line private generaliseCompleteLemma2 helper
(60 lines total, about 1.9x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_complete_lemma2"
  (fmap_as_finite_support_parameters := [s])]
theorem generaliseCompleteLemma2HOL (s : HolFiniteMapExact Nat InferT)
    (ts : List (Nat × InferT)) :
    (tWfs s ∧ (ts.map Prod.fst).Nodup ∧
      (∀ t ∈ ts.map Prod.snd, t = .app [] TC_unit ∨ ∃ tvs, t = .varDb tvs) ∧
      Disjoint s.domain (HolFiniteMapExact.empty.updateListEq ts).domain) →
      pureAddConstraints s (ts.map (fun p => (.uvar p.1, p.2))) (s.updateListEq ts) := by
  intro h
  rcases h with ⟨hw, hnodup, hvalsMap, hdisj⟩
  have hvals : ∀ p ∈ ts, p.2 = .app [] TC_unit ∨ ∃ tvs, p.2 = .varDb tvs := by
    intro p hp
    exact hvalsMap p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hdisj' : ∀ p ∈ ts, p.1 ∉ s.domain := by
    intro p hp hmem
    have hmemMap : p.1 ∈ ts.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hdom : p.1 ∈ (HolFiniteMapExact.empty.updateListEq ts).domain := by
      rw [domain_updateListEq]
      exact Set.mem_union_right _ (by simpa using hmemMap)
    exact (Set.disjoint_left.mp hdisj hmem) hdom
  exact generaliseCompleteLemma2 s ts hw hnodup hvals hdisj'

/-- Canonical-map parameter roundtrip for `generaliseCompleteLemma4HOL`'s `s`. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseCompleteLemma4HOL_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original local `generalise_complete_lemma4` (`inferPropsScript.sml:2388`):
substituting an empty-map variable table commutes with walking under the extended
map. The normalizer equals HOL's definition for well-formed substitutions only.
This theorem carries the t_wfs s premise and HOL's t_wfs extended-map premise.
Length note: HOL is 36 lines from the Theorem line through QED (2388-2423),
Lean is 20 lines for the wrapper plus the 52-line private
generaliseCompleteLemma4 helper (72 lines total, about 2.0x, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_complete_lemma4"
  (fmap_as_finite_support_parameters := [s])]
theorem generaliseCompleteLemma4HOL (s : HolFiniteMapExact Nat InferT) :
    tWfs s → ∀ (t : Nat) (s' : List (Nat × Nat)),
      (tWfs (s.updateListEq (s'.map (fun p => (p.1, InferT.varDb p.2)))) ∧
        (s'.map Prod.fst).Nodup ∧
        Disjoint s.domain (HolFiniteMapExact.empty.updateListEq
          (s'.map (fun p => (p.1, InferT.varDb p.2)))).domain) →
      inferSubstVar (HolFiniteMapExact.empty.updateListEq s') (tVwalk s t) =
        tVwalk (s.updateListEq (s'.map (fun p => (p.1, InferT.varDb p.2)))) t := by
  intro hw t s' h
  rcases h with ⟨hw1, hnodup, hdisj⟩
  have hdisj' : ∀ k ∈ s'.map Prod.fst, k ∉ s.domain := by
    intro k hk hmem
    have hk' : k ∈ (s'.map (fun p => (p.1, InferT.varDb p.2))).map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hk
    have hdom : k ∈ (HolFiniteMapExact.empty.updateListEq
        (s'.map (fun p => (p.1, InferT.varDb p.2)))).domain := by
      rw [domain_updateListEq]
      exact Set.mem_union_right _ (by simpa using hk')
    exact (Set.disjoint_left.mp hdisj hmem) hdom
  exact generaliseCompleteLemma4 s hw t s' hw1 hnodup hdisj'

/-- Canonical-map parameter roundtrip for `generaliseCompleteLemma5HOL`'s `s`. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseCompleteLemma5HOL_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original local `generalise_complete_lemma5` (`inferPropsScript.sml:2425`):
substituting an empty-map variable table commutes with normalisation under the
extended map. The normalizer equals HOL's definition for well-formed substitutions
only. This theorem carries the t_wfs s premise and HOL's t_wfs extended-map premise.
Length note: HOL is 28 lines from the Theorem line through QED (2425-2452),
Lean is 20 lines for the wrapper plus the 52-line private
generaliseCompleteLemma5 helper (72 lines total, about 2.6x, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_complete_lemma5"
  (fmap_as_finite_support_parameters := [s])]
theorem generaliseCompleteLemma5HOL (s : HolFiniteMapExact Nat InferT) :
    tWfs s → ∀ (t : InferT) (s' : List (Nat × Nat)),
      tWfs (s.updateListEq (s'.map (fun p => (p.1, InferT.varDb p.2)))) →
      ((s'.map Prod.fst).Nodup ∧
        Disjoint s.domain (HolFiniteMapExact.empty.updateListEq
          (s'.map (fun p => (p.1, InferT.varDb p.2)))).domain) →
      inferSubst (HolFiniteMapExact.empty.updateListEq s') (tWalkstar s t) =
        tWalkstar (s.updateListEq (s'.map (fun p => (p.1, InferT.varDb p.2)))) t := by
  intro hw t s' hw1 h
  rcases h with ⟨hnodup, hdisj⟩
  have hdisj' : ∀ k ∈ s'.map Prod.fst, k ∉ s.domain := by
    intro k hk hmem
    have hk' : k ∈ (s'.map (fun p => (p.1, InferT.varDb p.2))).map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hk
    have hdom : k ∈ (HolFiniteMapExact.empty.updateListEq
        (s'.map (fun p => (p.1, InferT.varDb p.2)))).domain := by
      rw [domain_updateListEq]
      exact Set.mem_union_right _ (by simpa using hk')
    exact (Set.disjoint_left.mp hdisj hmem) hdom
  exact generaliseCompleteLemma5 s hw t s' hw1 hnodup hdisj'

end Flapjack.Compiler.Inference.InferProps.Generalise
