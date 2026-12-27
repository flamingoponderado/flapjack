module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! Store-access source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Break down the `typeOp` premise for array length. -/
private theorem typeOp_alength (ts : List SemanticT) (t : SemanticT) :
    typeOp .alength ts t ↔
      ∃ (τ : SemanticT) (ctor : TypeIdent),
        ts = [.app [τ] ctor] ∧ ctor = TarrayNum ∧ t = Tint := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil =>
      cases t1 with
      | app ts1 ctor =>
        cases ts1 with
        | nil => simp [typeOp]
        | cons τ rest1 =>
          cases rest1 with
          | nil => simp [typeOp]
          | cons _ _ => simp [typeOp]
      | _ => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- Byte-array subscript preserves source typing. -/
theorem opTypeSound_aw8sub {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aw8sub ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aw8sub vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp] at htop
    | cons t2 rest2 =>
      cases rest2 with
      | nil =>
        simp [typeOp] at htop
        obtain ⟨ht1, ht2, ht⟩ := htop
        subst ht1
        subst ht2
        subst ht
        have hrel' := forall₂_reverse_target hrel
        obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
        obtain ⟨n, ws, hvw1, hstore, _⟩ := opTypeV_aw8_shape hok.1 hts hv1
        obtain ⟨i, hvw2⟩ := opTypeV_int_shape hok.1 hv2
        by_cases hneg : i < 0
        · refine ⟨tenvS, store, ffi, .err (.raise subExnV),
            storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2, hneg,
              readIndexed, boundsFailure]
          · exact opTypeV_subExn hok.2.2.1
        · cases hget : ws[i.toNat]? with
          | none =>
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2, hneg,
                hget, readIndexed, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          | some x =>
            refine ⟨tenvS, store, ffi, .val (.litv (.word8 x)),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2, hneg,
                hget, readIndexed]
            · exact TypeV.word8Lit 0 ctMap tenvS _
      | cons _ _ => simp [typeOp] at htop

/-- Byte-array update preserves source typing. -/
theorem opTypeSound_aw8update {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aw8update ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aw8update vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp] at htop
    | cons t2 rest2 =>
      cases rest2 with
      | nil => simp [typeOp] at htop
      | cons t3 rest3 =>
        cases rest3 with
        | nil =>
          simp [typeOp] at htop
          obtain ⟨ht1, ht2, ht3, ht⟩ := htop
          subst ht1
          subst ht2
          subst ht3
          subst ht
          have hrel' := forall₂_reverse_target hrel
          obtain ⟨v1, v2, v3, hvs, hv1, hv2, hv3⟩ := forall₂_triple hrel'
          obtain ⟨n, ws, hvw1, hstore, hlookup⟩ := opTypeV_aw8_shape hok.1 hts hv1
          obtain ⟨i, hvw2⟩ := opTypeV_int_shape hok.1 hv2
          obtain ⟨w, hvw3⟩ := opTypeV_word8_shape hok.1 hv3
          by_cases hbad : i < 0 ∨ ws.length ≤ i.toNat
          · have hcond : (decide (i < 0) || decide (ws.length ≤ i.toNat)) = true := by
              rcases hbad with h | h
              · simp [h]
              · simp [h]
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2,
                hvw3, updateIndexed, hcond, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          · have hcond : (decide (i < 0) || decide (ws.length ≤ i.toNat)) = false := by
              have h1 : ¬ i < 0 := fun h => hbad (Or.inl h)
              have h2 : ¬ ws.length ≤ i.toNat := fun h => hbad (Or.inr h)
              simp [h1, h2]
            obtain ⟨store', hassign, hstoreType⟩ :=
              storeAssign_type_sound ctMap tenvS store
                (.w8array (ws.set i.toNat w)) .w8arrayT n
                ⟨hts, hlookup, by simp [typeSv]⟩
            refine ⟨tenvS, store', ffi, .val (.conv none []),
              storeTypeExtension_refl tenvS, hstoreType, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2,
                hvw3, updateIndexed, hcond, hassign]
            · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)
        | cons _ _ => simp [typeOp] at htop

/-- Array subscript preserves source typing. -/
theorem opTypeSound_asub {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .asub ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .asub vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp] at htop
    | cons t2 rest2 =>
      cases rest2 with
      | nil =>
        simp [typeOp] at htop
        obtain ⟨ht2, ht1⟩ := htop
        subst ht2
        have ht1' : t1 = Tarray t := ht1.symm
        subst ht1'
        have hrel' := forall₂_reverse_target hrel
        obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
        obtain ⟨n, items, hvw1, hstore, hforall, _⟩ :=
          opTypeV_array_shape hok.1 hts hv1
        obtain ⟨i, hvw2⟩ := opTypeV_int_shape hok.1 hv2
        by_cases hneg : i < 0
        · refine ⟨tenvS, store, ffi, .err (.raise subExnV),
            storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2, hneg,
              readIndexed, boundsFailure]
          · exact opTypeV_subExn hok.2.2.1
        · cases hget : items[i.toNat]? with
          | none =>
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2, hneg,
                hget, readIndexed, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          | some x =>
            refine ⟨tenvS, store, ffi, .val x,
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2, hneg,
                hget, readIndexed]
            · have hmem : x ∈ items := by
                obtain ⟨hidx, hEq⟩ := List.getElem?_eq_some_iff.mp hget
                have hx := List.getElem_mem hidx
                rw [hEq] at hx
                exact hx
              exact hforall x hmem
      | cons _ _ => simp [typeOp] at htop

/-- Array length preserves source typing. -/
theorem opTypeSound_alength {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .alength ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .alength vs t := by
  rw [typeOp_alength] at htop
  obtain ⟨τ, ctor, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨n, items, hvw, hstore, _, _⟩ := opTypeV_array_shape hok.1 hts hv
  refine ⟨tenvS, store, ffi, .val (.litv (.intLit items.length)),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvw, hstore]
  · exact TypeV.intLit 0 ctMap tenvS items.length

/-- Array update preserves source typing. -/
theorem opTypeSound_aupdate {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aupdate ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aupdate vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp] at htop
    | cons t2 rest2 =>
      cases rest2 with
      | nil => simp [typeOp] at htop
      | cons t3 rest3 =>
        cases rest3 with
        | nil =>
          simp [typeOp] at htop
          obtain ⟨ht1, ht2, ht⟩ := htop
          subst ht1
          subst ht2
          subst ht
          have hrel' := forall₂_reverse_target hrel
          obtain ⟨v1, v2, v3, hvs, hv1, hv2, hv3⟩ := forall₂_triple hrel'
          obtain ⟨n, items, hvw1, hstore, hforall, hlookup⟩ :=
            opTypeV_array_shape hok.1 hts hv1
          obtain ⟨i, hvw2⟩ := opTypeV_int_shape hok.1 hv2
          by_cases hbad : i < 0 ∨ items.length ≤ i.toNat
          · have hcond : (decide (i < 0) || decide (items.length ≤ i.toNat)) = true := by
              rcases hbad with h | h
              · simp [h]
              · simp [h]
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2,
                updateIndexed, hcond, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          · have hcond : (decide (i < 0) || decide (items.length ≤ i.toNat)) = false := by
              have h1 : ¬ i < 0 := fun h => hbad (Or.inl h)
              have h2 : ¬ items.length ≤ i.toNat := fun h => hbad (Or.inr h)
              simp [h1, h2]
            have hset : ∀ x ∈ items.set i.toNat v3, TypeV 0 ctMap tenvS x t3 :=
              forall_mem_set items i.toNat v3 hforall hv3
            obtain ⟨store', hassign, hstoreType⟩ :=
              storeAssign_type_sound ctMap tenvS store
                (.varray (items.set i.toNat v3)) (.varrayT t3) n
                ⟨hts, hlookup, by simpa [typeSv] using hset⟩
            refine ⟨tenvS, store', ffi, .val (.conv none []),
              storeTypeExtension_refl tenvS, hstoreType, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2,
                updateIndexed, hcond, hassign]
            · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)
        | cons _ _ => simp [typeOp] at htop

end Flapjack.TypeSound
