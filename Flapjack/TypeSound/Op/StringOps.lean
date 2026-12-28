module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! String and byte-copy source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Copying a string preserves source typing. -/
theorem opTypeSound_copyStrStr {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .copyStrStr ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .copyStrStr vs t := by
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
          obtain ⟨s, hvw1⟩ := opTypeV_string_shape hok.1 hv1
          obtain ⟨off, hvw2⟩ := opTypeV_int_shape hok.1 hv2
          obtain ⟨len, hvw3⟩ := opTypeV_int_shape hok.1 hv3
          cases hcopy : copyArray (s.explode, off) len none with
          | none =>
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hvw3,
                hcopy, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          | some chars =>
            refine ⟨tenvS, store, ffi, .val (.litv (.strLit (.implode chars))),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hvw3, hcopy]
            · exact TypeV.stringLit 0 ctMap tenvS _
        | cons _ _ => simp [typeOp] at htop

/-- Copying a string into a byte array preserves source typing. -/
theorem opTypeSound_copyStrAw8 {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .copyStrAw8 ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .copyStrAw8 vs t := by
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
        | nil => simp [typeOp] at htop
        | cons t4 rest4 =>
          cases rest4 with
          | nil => simp [typeOp] at htop
          | cons t5 rest5 =>
            cases rest5 with
            | nil =>
              simp [typeOp] at htop
              obtain ⟨ht1, ht2, ht3, ht4, ht5, ht⟩ := htop
              subst ht1
              subst ht2
              subst ht3
              subst ht4
              subst ht5
              subst ht
              have hrel' := forall₂_reverse_target hrel
              obtain ⟨v1, v2, v3, v4, v5, hvs, hv1, hv2, hv3, hv4, hv5⟩ :=
                forall₂_five hrel'
              obtain ⟨s, hvw1⟩ := opTypeV_string_shape hok.1 hv1
              obtain ⟨off, hvw2⟩ := opTypeV_int_shape hok.1 hv2
              obtain ⟨len, hvw3⟩ := opTypeV_int_shape hok.1 hv3
              obtain ⟨n, bytes, hvw4, hstore, hlookup⟩ :=
                opTypeV_aw8_shape hok.1 hts hv4
              obtain ⟨dstoff, hvw5⟩ := opTypeV_int_shape hok.1 hv5
              cases hcopy : copyArray (s.explode, off) len (some (bytes, dstoff)) with
              | none =>
                refine ⟨tenvS, store, ffi, .err (.raise subExnV),
                  storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
                · rw [hvs]
                  simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hvw3,
                    hvw4, hstore, hvw5, hcopy, boundsFailure]
                · exact opTypeV_subExn hok.2.2.1
              | some result =>
                obtain ⟨store', hassign, hstoreType⟩ :=
                  storeAssign_type_sound ctMap tenvS store
                    (.w8array result) .w8arrayT n
                    ⟨hts, hlookup, by simp [typeSv]⟩
                refine ⟨tenvS, store', ffi, .val (.conv none []),
                  storeTypeExtension_refl tenvS, hstoreType, ?_, ?_⟩
                · rw [hvs]
                  simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hvw3,
                    hvw4, hstore, hvw5, hcopy, hassign]
                · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)
            | cons _ _ => simp [typeOp] at htop

/-- Copying a byte array into a string preserves source typing. -/
theorem opTypeSound_copyAw8Str {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .copyAw8Str ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .copyAw8Str vs t := by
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
          obtain ⟨n, bytes, hvw1, hstore, _⟩ := opTypeV_aw8_shape hok.1 hts hv1
          obtain ⟨off, hvw2⟩ := opTypeV_int_shape hok.1 hv2
          obtain ⟨len, hvw3⟩ := opTypeV_int_shape hok.1 hv3
          cases hcopy : copyArray (bytes, off) len none with
          | none =>
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2,
                hvw3, hcopy, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          | some result =>
            refine ⟨tenvS, store, ffi, .val (.litv (.strLit (.implode result))),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstore, hvw2,
                hvw3, hcopy]
            · exact TypeV.stringLit 0 ctMap tenvS _
        | cons _ _ => simp [typeOp] at htop

/-- Copying between two byte arrays preserves source typing. -/
theorem opTypeSound_copyAw8Aw8 {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .copyAw8Aw8 ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .copyAw8Aw8 vs t := by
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
        | nil => simp [typeOp] at htop
        | cons t4 rest4 =>
          cases rest4 with
          | nil => simp [typeOp] at htop
          | cons t5 rest5 =>
            cases rest5 with
            | nil =>
              simp [typeOp] at htop
              obtain ⟨ht1, ht2, ht3, ht4, ht5, ht⟩ := htop
              subst ht1
              subst ht2
              subst ht3
              subst ht4
              subst ht5
              subst ht
              have hrel' := forall₂_reverse_target hrel
              obtain ⟨v1, v2, v3, v4, v5, hvs, hv1, hv2, hv3, hv4, hv5⟩ :=
                forall₂_five hrel'
              obtain ⟨ns, src, hvw1, hstoreSrc, _⟩ :=
                opTypeV_aw8_shape hok.1 hts hv1
              obtain ⟨off, hvw2⟩ := opTypeV_int_shape hok.1 hv2
              obtain ⟨len, hvw3⟩ := opTypeV_int_shape hok.1 hv3
              obtain ⟨nd, dst, hvw4, hstoreDst, hlookupDst⟩ :=
                opTypeV_aw8_shape hok.1 hts hv4
              obtain ⟨dstoff, hvw5⟩ := opTypeV_int_shape hok.1 hv5
              cases hcopy : copyArray (src, off) len (some (dst, dstoff)) with
              | none =>
                refine ⟨tenvS, store, ffi, .err (.raise subExnV),
                  storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
                · rw [hvs]
                  simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstoreSrc,
                    hvw2, hvw3, hvw4, hstoreDst, hvw5, hcopy, boundsFailure]
                · exact opTypeV_subExn hok.2.2.1
              | some result =>
                obtain ⟨store', hassign, hstoreType⟩ :=
                  storeAssign_type_sound ctMap tenvS store
                    (.w8array result) .w8arrayT nd
                    ⟨hts, hlookupDst, by simp [typeSv]⟩
                refine ⟨tenvS, store', ffi, .val (.conv none []),
                  storeTypeExtension_refl tenvS, hstoreType, ?_, ?_⟩
                · rw [hvs]
                  simp [doApp, doAppNumericCore, doAppBasic, hvw1, hstoreSrc,
                    hvw2, hvw3, hvw4, hstoreDst, hvw5, hcopy, hassign]
                · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)
            | cons _ _ => simp [typeOp] at htop

/-- Character-list implosion preserves source typing. -/
theorem opTypeSound_implode {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .implode ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .implode vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil =>
      simp [typeOp] at htop
      obtain ⟨ht1, ht⟩ := htop
      subst ht1
      subst ht
      have hrel' := forall₂_reverse_target hrel
      obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
      obtain ⟨_, _, _, hchar, _⟩ :=
        hasListsValueToList ctMap 0 tenvS Tchar v ⟨hok.1, hok.2.2.2, hv⟩
      obtain ⟨chars, hchars⟩ := hchar rfl
      refine ⟨tenvS, store, ffi, .val (.litv (.strLit (.implode chars))),
        storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
      · rw [hvs]
        simp [doApp, doAppNumericCore, doAppBasic, hchars]
      · exact TypeV.stringLit 0 ctMap tenvS _
    | cons _ _ => simp [typeOp] at htop

/-- String explosion preserves source typing. -/
theorem opTypeSound_explode {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .explode ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .explode vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil =>
      simp [typeOp] at htop
      obtain ⟨ht1, ht⟩ := htop
      subst ht1
      subst ht
      have hrel' := forall₂_reverse_target hrel
      obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
      obtain ⟨s, hvw⟩ := opTypeV_string_shape hok.1 hv
      refine ⟨tenvS, store, ffi,
        .val (listToValue (s.explode.map (.litv ∘ Lit.char))),
        storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
      · rw [hvs]
        simp [doApp, doAppNumericCore, doAppBasic, hvw]
      · simpa [Function.comp_def] using
          opTypeV_charList_toValue ctMap tenvS hok.2.2.2 s.explode
    | cons _ _ => simp [typeOp] at htop

/-- String subscript preserves source typing. -/
theorem opTypeSound_strsub {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .strsub ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .strsub vs t := by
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
        obtain ⟨s, hvw1⟩ := opTypeV_string_shape hok.1 hv1
        obtain ⟨i, hvw2⟩ := opTypeV_int_shape hok.1 hv2
        by_cases hneg : i < 0
        · refine ⟨tenvS, store, ffi, .err (.raise subExnV),
            storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hneg,
              readIndexed, boundsFailure]
          · exact opTypeV_subExn hok.2.2.1
        · cases hget : s.explode[i.toNat]? with
          | none =>
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hneg,
                hget, readIndexed, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          | some c =>
            refine ⟨tenvS, store, ffi, .val (.litv (.char c)),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hneg,
                hget, readIndexed]
            · exact TypeV.charLit 0 ctMap tenvS _
      | cons _ _ => simp [typeOp] at htop

/-- String concatenation preserves source typing. -/
theorem opTypeSound_strcat {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .strcat ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .strcat vs t := by
  cases ts with
  | nil => simp [typeOp] at htop
  | cons t1 rest =>
    cases rest with
    | nil =>
      simp [typeOp] at htop
      obtain ⟨ht1, ht⟩ := htop
      subst ht1
      subst ht
      have hrel' := forall₂_reverse_target hrel
      obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
      obtain ⟨parts, hvl, _, _, hstr⟩ :=
        hasListsValueToList ctMap 0 tenvS Tstring v ⟨hok.1, hok.2.2.2, hv⟩
      obtain ⟨result, hstrResult⟩ := hstr rfl
      refine ⟨tenvS, store, ffi, .val (.litv (.strLit result)),
        storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
      · rw [hvs]
        simp [doApp, doAppNumericCore, doAppBasic, hvl, hstrResult]
      · exact TypeV.stringLit 0 ctMap tenvS _
    | cons _ _ => simp [typeOp] at htop

end Flapjack.TypeSound
