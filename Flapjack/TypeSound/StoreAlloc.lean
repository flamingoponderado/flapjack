module

public import Flapjack.TypeSysProps.Weakening

@[expose] public section

/-! Store allocation preserves store typing. This is the counterpart of
`store_alloc_type_sound` from `typeSoundScript.sml`, whose proof needs the
store-value weakening lemma `type_sv_weakening`; that lemma lives in the
constructor-map weakening module, so this declaration is kept in its own module
rather than in `TypeSound/Basic.lean`. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.HolFiniteMapExact
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.TypeSoundInvariants
  Flapjack.TypeSysProps

/-- Original `store_alloc_type_sound` (`typeSoundScript.sml:576`): allocating a
typed store value yields a store whose typing extends the previous one, records
the new value's type at the fresh location and keeps the store typing. The
`ctMap_ok` premise is retained from the source even though the source proof does
not use it. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "store_alloc_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])
  (fmap_as_finite_support_existentials := [tenvSImpl])]
theorem storeAlloc_type_sound
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (store : Store Value)
    (sv : StoreValue Value) (st : StoreT)
    (h : ctMapOk ctMap ∧ typeS ctMap store tenvS ∧ typeSv ctMap tenvS sv st) :
    ∃ (store' : Store Value), ∃ (tenvSImpl : HolFiniteMapExact Nat StoreT), ∃ (n : Nat),
      storeTypeExtension tenvS tenvSImpl ∧
      storeAlloc sv store = (store', n) ∧ typeS ctMap store' tenvSImpl ∧
      tenvSImpl.lookup n = some st := by
  obtain ⟨_hok, htypes, hsv⟩ := h
  have hnone : tenvS.lookup store.length = none := by
    cases h : tenvS.lookup store.length with
    | none => rfl
    | some t =>
      exfalso
      obtain ⟨v, hv⟩ := (htypes store.length).1.mp ⟨t, h⟩
      rw [storeLookup, List.getElem?_eq_none (by simp)] at hv
      exact absurd hv (by simp)
  have hupd : ∀ loc, (tenvS.update (store.length, st)).lookup loc =
      if loc = store.length then some st else tenvS.lookup loc := by
    intro loc
    rw [show (tenvS.update (store.length, st)).lookup loc =
      FUPDATE tenvS.lookup (store.length, st) loc from rfl, FUPDATE]
    by_cases h : store.length = loc
    · rw [ite_eq_left (beq_iff_eq.mpr h), ite_eq_left h.symm]
    · rw [ite_eq_right (beq_iff_eq.not.mpr h), ite_eq_right (by omega)]
  refine ⟨store ++ [sv], tenvS.update (store.length, st), store.length, ?_, ?_, ?_, ?_⟩
  · refine ⟨empty.update (store.length, st), ?_, ?_⟩
    · cases tenvS with
      | mk tl ts =>
        let m : HolFiniteMapExact Nat StoreT := { lookup := tl, finiteSupport := ts }
        have hfun : ∀ key : Nat,
            (m.update (store.length, st)).lookup key =
              ((empty.update (store.length, st)).union m).lookup key := by
          intro key
          by_cases hk : store.length = key
          · simp [m, HolFiniteMapExact.update, HolFiniteMapExact.union,
              HolFiniteMapExact.empty, FUPDATE, hk]
          · simp [m, HolFiniteMapExact.update, HolFiniteMapExact.union,
              HolFiniteMapExact.empty, FUPDATE, hk]
        dsimp only [m] at hfun ⊢
        simp only [HolFiniteMapExact.update, HolFiniteMapExact.union, HolFiniteMapExact.empty]
        congr 1
        exact funext hfun
    · intro l
      by_cases hk : l = store.length
      · subst hk
        exact Or.inr hnone
      · left
        have hne : (store.length == l) = false :=
          beq_eq_false_iff_ne.mpr (by simpa [eq_comm] using hk)
        simp [HolFiniteMapExact.update, HolFiniteMapExact.empty, FUPDATE, hne]
  · rfl
  · have hweakS : weakS (tenvS.update (store.length, st)) tenvS :=
      weakS_bind store.length st tenvS hnone
    intro loc
    by_cases hlt : loc < store.length
    · have hstore : storeLookup loc (store ++ [sv]) = storeLookup loc store := by
        simp [storeLookup, List.getElem?_append, hlt]
      have htype : (tenvS.update (store.length, st)).lookup loc = tenvS.lookup loc := by
        rw [hupd]
        exact ite_eq_right (by omega)
      refine ⟨?_, ?_⟩
      · rw [htype, hstore]
        exact (htypes loc).1
      · intro t v hv
        rw [htype, hstore] at hv
        exact typeSv_weakening ctMap tenvS t v ctMap (tenvS.update (store.length, st))
          ⟨(htypes loc).2 t v hv, weakCT_refl ctMap, hweakS⟩
    · by_cases heq : loc = store.length
      · subst heq
        have hstore : storeLookup store.length (store ++ [sv]) = some sv := by
          simp [storeLookup]
        have htype : (tenvS.update (store.length, st)).lookup store.length = some st := by
          rw [hupd]
          exact ite_eq_left rfl
        refine ⟨?_, ?_⟩
        · constructor
          · intro _
            exact ⟨sv, hstore⟩
          · intro _
            exact ⟨st, htype⟩
        · intro t v hv
          rw [htype] at hv
          rw [hstore] at hv
          obtain ⟨h1, h2⟩ := hv
          simp only [Option.some.injEq] at h1 h2
          subst h1
          subst h2
          exact typeSv_weakening ctMap tenvS st sv ctMap (tenvS.update (store.length, st))
            ⟨hsv, weakCT_refl ctMap, hweakS⟩
      · have hlt' : store.length < loc := by omega
        have hnil : ([sv] : List (StoreValue Value))[loc - store.length]? = none := by
          rw [List.getElem?_eq_none]
          simp only [List.length_cons, List.length_nil]
          omega
        have hstoreS : storeLookup loc store = none := by
          rw [storeLookup, List.getElem?_eq_none (by omega)]
        have hstore : storeLookup loc (store ++ [sv]) = none := by
          rw [storeLookup, List.getElem?_append, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hlt'))]
          exact hnil
        have htype : (tenvS.update (store.length, st)).lookup loc = tenvS.lookup loc := by
          rw [hupd]
          exact ite_eq_right (by omega)
        refine ⟨?_, ?_⟩
        · constructor
          · intro h
            obtain ⟨t, ht⟩ := h
            rw [htype] at ht
            obtain ⟨v, hv⟩ := (htypes loc).1.mp ⟨t, ht⟩
            rw [hstoreS] at hv
            exact absurd hv (by simp)
          · intro h
            obtain ⟨v, hv⟩ := h
            rw [hstore] at hv
            exact absurd hv (by simp)
        · intro t v hv
          rw [hstore] at hv
          exact absurd hv (by simp)
  · rw [hupd]
    exact ite_eq_left rfl

/-- Canonical-map codec witness for `store_alloc_type_sound`'s constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_storeAlloc_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `store_alloc_type_sound`'s store typing. -/
theorem holFmapAsFiniteSupportParamWitness_storeAlloc_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `store_alloc_type_sound`'s existential
extended store typing. HOL's existential binder `tenvS'` is renamed `tenvSImpl`
because the qualifier witness-name check cannot match a prime-suffixed name; the
renaming is alpha-equivalent. -/
theorem holFmapAsFiniteSupportExistentialWitness_storeAlloc_type_sound_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).lookup = tenvSImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).finiteSupport =
        tenvSImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl) = tenvSImpl := by
  cases tenvSImpl
  exact ⟨rfl, rfl, rfl⟩

end Flapjack.TypeSound
