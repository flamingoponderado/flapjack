module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! Store-allocation source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Assignment through a reference preserves source typing. -/
theorem opTypeSound_opassign {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .opassign ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .opassign vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp] at htop
    | cons t2 rest2 =>
      cases rest2 with
      | nil =>
        simp [typeOp] at htop
        obtain ⟨ht1, ht⟩ := htop
        subst ht1
        subst ht
        have hrel' := forall₂_reverse_target hrel
        obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
        obtain ⟨n, v2', hvw, hstore, hlookup, _⟩ :=
          opTypeV_ref_shape hok.1 hts hv1
        obtain ⟨store', hassign, hstoreType⟩ :=
          storeAssign_type_sound ctMap tenvS store (.refv v2) (.refT t2) n
            ⟨hts, hlookup, by simpa [typeSv] using hv2⟩
        refine ⟨tenvS, store', ffi, .val (.conv none []),
          storeTypeExtension_refl tenvS, hstoreType, ?_, ?_⟩
        · rw [hvs]
          simp [doApp, doAppNumericCore, doAppBasic, hvw, hassign]
        · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)
      | cons _ _ => simp [typeOp] at htop

/-- Reference allocation preserves source typing. -/
theorem opTypeSound_opref {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .opref ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .opref vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil =>
      simp [typeOp] at htop
      subst htop
      have hrel' := forall₂_reverse_target hrel
      obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
      obtain ⟨store', tenvSImpl, n, hext, halloc, hstoreType, hlookup⟩ :=
        storeAlloc_type_sound ctMap tenvS store (.refv v) (.refT t1)
          ⟨hok.1, hts, by simpa [typeSv] using hv⟩
      have hfree : checkFreevars 0 [] t1 = true :=
        typeVFreevars 0 ctMap tenvS v t1 hv
      refine ⟨tenvSImpl, store', ffi, .val (.loc true n),
        hext, hstoreType, ?_, ?_⟩
      · rw [hvs]
        simp [doApp, doAppNumericCore, doAppBasic, halloc]
      · exact TypeV.reference 0 ctMap tenvSImpl n t1 hfree hlookup
    | cons _ _ => simp [typeOp] at htop

/-- Byte-array allocation preserves source typing. -/
theorem opTypeSound_aw8alloc {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aw8alloc ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aw8alloc vs t := by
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
        obtain ⟨size, hv1Eq⟩ := opTypeV_int_shape hok.1 hv1
        obtain ⟨word, hv2Eq⟩ := opTypeV_word8_shape hok.1 hv2
        by_cases hneg : size < 0
        · refine ⟨tenvS, store, ffi, .err (.raise subExnV),
            storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hv1Eq, hv2Eq, hneg,
              boundsFailure]
          · exact opTypeV_subExn hok.2.2.1
        · obtain ⟨store', tenvSImpl, n, hext, halloc, hstoreType, hlookup⟩ :=
            storeAlloc_type_sound ctMap tenvS store
              (.w8array (List.replicate size.toNat word)) .w8arrayT
              ⟨hok.1, hts, by simp [typeSv]⟩
          refine ⟨tenvSImpl, store', ffi, .val (.loc true n),
            hext, hstoreType, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hv1Eq, hv2Eq, hneg, halloc]
          · exact TypeV.byteArray 0 ctMap tenvSImpl n hlookup
      | cons _ _ => simp [typeOp] at htop

/-- Array allocation preserves source typing. -/
theorem opTypeSound_aalloc {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aalloc ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aalloc vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp] at htop
    | cons t2 rest2 =>
      cases rest2 with
      | nil =>
        simp [typeOp] at htop
        obtain ⟨ht1, ht⟩ := htop
        subst ht1
        subst ht
        have hrel' := forall₂_reverse_target hrel
        obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
        obtain ⟨size, hv1Eq⟩ := opTypeV_int_shape hok.1 hv1
        have hrep : ∀ x ∈ List.replicate size.toNat v2,
            TypeV 0 ctMap tenvS x t2 := by
          intro x hx
          rw [List.eq_of_mem_replicate hx]
          exact hv2
        by_cases hneg : size < 0
        · refine ⟨tenvS, store, ffi, .err (.raise subExnV),
            storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hv1Eq, hneg, boundsFailure]
          · exact opTypeV_subExn hok.2.2.1
        · obtain ⟨store', tenvSImpl, n, hext, halloc, hstoreType, hlookup⟩ :=
            storeAlloc_type_sound ctMap tenvS store
              (.varray (List.replicate size.toNat v2)) (.varrayT t2)
              ⟨hok.1, hts, by simpa [typeSv] using hrep⟩
          have hfree : checkFreevars 0 [] t2 = true :=
            typeVFreevars 0 ctMap tenvS v2 t2 hv2
          refine ⟨tenvSImpl, store', ffi, .val (.loc true n),
            hext, hstoreType, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hv1Eq, hneg, halloc]
          · exact TypeV.array 0 ctMap tenvSImpl n t2 hfree hlookup
      | cons _ _ => simp [typeOp] at htop

/-- Empty-array allocation preserves source typing. -/
theorem opTypeSound_aallocEmpty {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aallocEmpty ts t) (hfree : checkFreevars 0 [] t = true)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aallocEmpty vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil =>
      simp [typeOp] at htop
      obtain ⟨ht1, h2⟩ := htop
      subst ht1
      obtain ⟨t2, ht⟩ := h2
      subst ht
      have hrel' := forall₂_reverse_target hrel
      obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
      obtain ⟨vals, hvw, hlen⟩ := opTypeV_tuple_shape hok.1 hv
      have hnil : vals = [] :=
        List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst hnil
      obtain ⟨store', tenvSImpl, n, hext, halloc, hstoreType, hlookup⟩ :=
        storeAlloc_type_sound ctMap tenvS store (.varray []) (.varrayT t2)
          ⟨hok.1, hts, by simp [typeSv]⟩
      have hfreeT2 : checkFreevars 0 [] t2 = true := by
        simpa [Tarray, checkFreevars, checkFreevarsList] using hfree
      refine ⟨tenvSImpl, store', ffi, .val (.loc true n),
        hext, hstoreType, ?_, ?_⟩
      · rw [hvs]
        simp [doApp, doAppNumericCore, doAppBasic, hvw, halloc]
      · exact TypeV.array 0 ctMap tenvSImpl n t2 hfreeT2 hlookup
    | cons _ _ => simp [typeOp] at htop

end Flapjack.TypeSound
