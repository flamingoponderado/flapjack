module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! Simple source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Break down the `typeOp` premise for a word8 shift. -/
private theorem typeOp_shift8 (shift : Shift) (amount : Nat)
    (ts : List SemanticT) (t : SemanticT) :
    typeOp (.shift .w8 shift amount) ts t ↔
      ∃ t1, ts = [t1] ∧ t1 = Tword8 ∧ t = Tword8 := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- Word8 shift preserves source typing. -/
theorem opTypeSound_shift8 {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ) (shift : Shift) (amount : Nat)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp (.shift .w8 shift amount) ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi (.shift .w8 shift amount) vs t := by
  rw [typeOp_shift8] at htop
  obtain ⟨t1, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨w, hvw⟩ := opTypeV_word8_shape hok.1 hv
  refine ⟨tenvS, store, ffi, .val (.litv (.word8 (shift8Lookup shift w amount))),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvw]
  · exact TypeV.word8Lit 0 ctMap tenvS _

/-- Break down the `typeOp` premise for a word64 shift. -/
private theorem typeOp_shift64 (shift : Shift) (amount : Nat)
    (ts : List SemanticT) (t : SemanticT) :
    typeOp (.shift .w64 shift amount) ts t ↔
      ∃ t1, ts = [t1] ∧ t1 = Tword64 ∧ t = Tword64 := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- Word64 shift preserves source typing. -/
theorem opTypeSound_shift64 {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ) (shift : Shift) (amount : Nat)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp (.shift .w64 shift amount) ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi (.shift .w64 shift amount) vs t := by
  rw [typeOp_shift64] at htop
  obtain ⟨t1, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨w, hvw⟩ := opTypeV_word64_shape hok.1 hv
  refine ⟨tenvS, store, ffi, .val (.litv (.word64 (shift64Lookup shift w amount))),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvw]
  · exact TypeV.word64Lit 0 ctMap tenvS _

/-- Break down the `typeOp` premise for string length. -/
private theorem typeOp_strlen (ts : List SemanticT) (t : SemanticT) :
    typeOp .strlen ts t ↔ ∃ t1, ts = [t1] ∧ t1 = Tstring ∧ t = Tint := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- String length preserves source typing. -/
theorem opTypeSound_strlen {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .strlen ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .strlen vs t := by
  rw [typeOp_strlen] at htop
  obtain ⟨t1, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨s, hvs'⟩ := opTypeV_string_shape hok.1 hv
  refine ⟨tenvS, store, ffi, .val (.litv (.intLit s.explode.length)),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvs']
  · exact TypeV.intLit 0 ctMap tenvS _

/-- Break down the `typeOp` premise for vector length. -/
private theorem typeOp_vlength (ts : List SemanticT) (t : SemanticT) :
    typeOp .vlength ts t ↔
      ∃ (τ : SemanticT) (ctor : TypeIdent),
        ts = [.app [τ] ctor] ∧ ctor = TvectorNum ∧ t = Tint := by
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

/-- Vector length preserves source typing. -/
theorem opTypeSound_vlength {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .vlength ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .vlength vs t := by
  rw [typeOp_vlength] at htop
  obtain ⟨τ, ctor, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨items, hvt, _⟩ := opTypeV_vector_shape hok.1 hv
  refine ⟨tenvS, store, ffi, .val (.litv (.intLit items.length)),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvt]
  · exact TypeV.intLit 0 ctMap tenvS _

/-- Break down the `typeOp` premise for `configGC`. -/
private theorem typeOp_configGC (ts : List SemanticT) (t : SemanticT) :
    typeOp .configGC ts t ↔
      ∃ t1 t2, ts = [t1, t2] ∧ t1 = Tint ∧ t2 = Tint ∧ t = Ttup [] := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons t2 rest2 =>
      cases rest2 with
      | nil => simp [typeOp, and_assoc]
      | cons _ _ => simp [typeOp]

/-- Garbage-collector configuration preserves source typing. -/
theorem opTypeSound_configGC {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .configGC ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .configGC vs t := by
  rw [typeOp_configGC] at htop
  obtain ⟨t1, t2, rfl, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
  obtain ⟨n1, h1⟩ := opTypeV_int_shape hok.1 hv1
  obtain ⟨n2, h2⟩ := opTypeV_int_shape hok.1 hv2
  refine ⟨tenvS, store, ffi, .val (.conv none []),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, h1, h2]
  · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)

/-- Break down the `typeOp` premise for byte-array length. -/
private theorem typeOp_aw8length (ts : List SemanticT) (t : SemanticT) :
    typeOp .aw8length ts t ↔
      ∃ t1, ts = [t1] ∧ t1 = Tword8array ∧ t = Tint := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- Byte-array length preserves source typing. -/
theorem opTypeSound_aw8length {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .aw8length ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .aw8length vs t := by
  rw [typeOp_aw8length] at htop
  obtain ⟨t1, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨n, ws, hvw, hstore, _⟩ := opTypeV_aw8_shape hok.1 hts hv
  refine ⟨tenvS, store, ffi, .val (.litv (.intLit ws.length)),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvw, hstore]
  · exact TypeV.intLit 0 ctMap tenvS ws.length

/-- Break down the `typeOp` premise for pointer dereference. -/
private theorem typeOp_opderef (ts : List SemanticT) (t : SemanticT) :
    typeOp .opderef ts t ↔ ∃ t1, ts = [t1] ∧ t1 = Tref t := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- Pointer dereference preserves source typing. -/
theorem opTypeSound_opderef {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .opderef ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .opderef vs t := by
  rw [typeOp_opderef] at htop
  obtain ⟨t1, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨n, v2, hvw, hstore, _, hv2⟩ := opTypeV_ref_shape hok.1 hts hv
  refine ⟨tenvS, store, ffi, .val v2,
    storeTypeExtension_refl tenvS, hts, ?_, hv2⟩
  rw [hvs]
  simp [doApp, doAppNumericCore, doAppBasic, hvw, hstore]

end Flapjack.TypeSound
