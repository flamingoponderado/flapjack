import Flapjack

namespace Flapjack

open Flapjack

theorem holALookup_reverse_exists {K V : Type} (entries : List (K × V)) (key : K) :
    (∃ value, holALookup entries.reverse key = some value) ↔
      ∃ value, holALookup entries key = some value := by
  simp only [holALookup_exists_iff, List.mem_reverse]

theorem holALookup_reverse_none {K V : Type} (entries : List (K × V)) (key : K) :
    holALookup entries.reverse key = none ↔ holALookup entries key = none := by
  constructor
  · intro h
    cases hk : holALookup entries key with
    | none => rfl
    | some value =>
      obtain ⟨w, hw⟩ := (holALookup_reverse_exists entries key).mpr ⟨value, hk⟩
      rw [h] at hw
      simp at hw
  · intro h
    cases hk : holALookup entries.reverse key with
    | none => rfl
    | some value =>
      obtain ⟨w, hw⟩ := (holALookup_reverse_exists entries key).mp ⟨value, hk⟩
      rw [h] at hw
      simp at hw

theorem holALookup_append_none_right {K V : Type} (left right : List (K × V)) (key : K)
    (h : holALookup right key = none) :
    holALookup (left ++ right) key = holALookup left key := by
  rw [holALookup_append, h]
  cases hl : holALookup left key with
  | none => rfl
  | some value => rfl

theorem holALookup_reverse_cons_some {K V : Type} (key : K) (value : V)
    (rest : List (K × V)) (target : V) :
    holALookup ((key, value) :: rest).reverse key = some target ↔
      holALookup rest.reverse key = some target ∨
        (holALookup rest.reverse key = none ∧ value = target) := by
  rw [List.reverse_cons, holALookup_append]
  have hsingle : holALookup [(key, value)] key = some value := by simp [holALookup]
  rw [hsingle]
  cases hA : holALookup rest.reverse key with
  | none => simp
  | some w => simp

theorem fupdateListHOL_lookup_none {α β : Type} [DecidableEq α] (f : FiniteMap α β)
    (entries : List (α × β)) (key : α) :
    FUPDATE_LIST_HOL f entries key = none ↔
      f key = none ∧ holALookup entries key = none := by
  induction entries generalizing f with
  | nil => simp [FUPDATE_LIST_HOL, holALookup]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    rw [FUPDATE_LIST_HOL_cons, ih (FUPDATE_HOL f (k, v))]
    by_cases same : key = k
    · subst k
      have hupd : FUPDATE_HOL f (key, v) key = some v := by simp [FUPDATE_HOL]
      have hcons : holALookup ((key, v) :: rest) key = some v := by simp [holALookup]
      simp [hupd, hcons]
    · have hupd : FUPDATE_HOL f (k, v) key = f key := by simp [FUPDATE_HOL, same]
      have hcons : holALookup ((k, v) :: rest) key = holALookup rest key := by
        simp [holALookup, same]
      simp [hupd, hcons]

theorem fupdateListHOL_lookup_some {α β : Type} [DecidableEq α] (f : FiniteMap α β)
    (entries : List (α × β)) (key : α) (value : β) :
    FUPDATE_LIST_HOL f entries key = some value ↔
      holALookup entries.reverse key = some value ∨
        (holALookup entries key = none ∧ f key = some value) := by
  induction entries generalizing f with
  | nil => simp [FUPDATE_LIST_HOL, holALookup]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    rw [FUPDATE_LIST_HOL_cons, ih (FUPDATE_HOL f (k, v))]
    by_cases same : key = k
    · subst k
      have hupd : FUPDATE_HOL f (key, v) key = some v := by simp [FUPDATE_HOL]
      have hcons : holALookup ((key, v) :: rest) key = some v := by simp [holALookup]
      rw [hupd, hcons, holALookup_reverse_cons_some key v rest value]
      simp [holALookup_reverse_none rest key]
    · have hupd : FUPDATE_HOL f (k, v) key = f key := by simp [FUPDATE_HOL, same]
      have hcons : holALookup ((k, v) :: rest) key = holALookup rest key := by
        simp [holALookup, same]
      have hrev : holALookup (rest.reverse ++ [(k, v)]) key = holALookup rest.reverse key :=
        holALookup_append_none_right rest.reverse [(k, v)] key (by simp [holALookup, same])
      simp [List.reverse_cons, hrev, hupd, hcons]

theorem lookup_updateListEq_none {α β : Type} [DecidableEq α]
    (key : α) (m : HolFiniteMapExact α β) (entries : List (α × β)) :
    (m.updateListEq entries).lookup key = none ↔
      m.lookup key = none ∧ holALookup entries key = none := by
  rw [HolFiniteMapExact.lookup_updateListEq]
  exact fupdateListHOL_lookup_none m.lookup entries key

theorem lookup_updateListEq_some {α β : Type} [DecidableEq α]
    (key : α) (m : HolFiniteMapExact α β) (entries : List (α × β)) (value : β) :
    (m.updateListEq entries).lookup key = some value ↔
      holALookup entries.reverse key = some value ∨
        (holALookup entries key = none ∧ m.lookup key = some value) := by
  rw [HolFiniteMapExact.lookup_updateListEq]
  exact fupdateListHOL_lookup_some m.lookup entries key value

theorem holFmapAsFiniteSupportParamWitness_lookup_updateListEq_none_m {α β : Type}
    (m : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m) m.finiteSupport = m := by
  cases m
  rfl

theorem holFmapAsFiniteSupportParamWitness_lookup_updateListEq_some_m {α β : Type}
    (m : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m) m.finiteSupport = m := by
  cases m
  rfl

end Flapjack
