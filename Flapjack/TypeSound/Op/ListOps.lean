module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! List, vector and FFI source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Break down the `typeOp` premise for list-to-vector conversion. -/
private theorem typeOp_vfromList (ts : List SemanticT) (t : SemanticT) :
    typeOp .vfromList ts t ↔
      ∃ (τ : SemanticT) (ctor : TypeIdent),
        ts = [.app [τ] ctor] ∧ ctor = TlistNum ∧ t = Tvector τ := by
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

/-- List-to-vector conversion preserves source typing. -/
theorem opTypeSound_vfromList {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .vfromList ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .vfromList vs t := by
  rw [typeOp_vfromList] at htop
  obtain ⟨τ, ctor, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  obtain ⟨items, hvl, hforall, _, _⟩ :=
    hasListsValueToList ctMap 0 tenvS τ v ⟨hok.1, hok.2.2.2, hv⟩
  have hfree : checkFreevars 0 [] τ = true := by
    have h := typeVFreevars 0 ctMap tenvS v (Tlist τ) hv
    simpa [Tlist, checkFreevars, checkFreevarsList] using h
  have hforall' : ∀ x ∈ items, TypeV 0 ctMap tenvS x τ :=
    List.forall_iff_forall_mem.mp hforall
  refine ⟨tenvS, store, ffi, .val (.vectorv items),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvl]
  · exact TypeV.vector 0 ctMap tenvS items τ hfree hforall'

/-- Vector subscript preserves source typing. -/
theorem opTypeSound_vsub {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .vsub ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .vsub vs t := by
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
        have ht1' : t1 = Tvector t := ht1.symm
        subst ht1'
        have hrel' := forall₂_reverse_target hrel
        obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
        obtain ⟨items, hvw1, hforall⟩ := opTypeV_vector_shape hok.1 hv1
        obtain ⟨i, hvw2⟩ := opTypeV_int_shape hok.1 hv2
        by_cases hneg : i < 0
        · refine ⟨tenvS, store, ffi, .err (.raise subExnV),
            storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hneg,
              readIndexed, boundsFailure]
          · exact opTypeV_subExn hok.2.2.1
        · cases hget : items[i.toNat]? with
          | none =>
            refine ⟨tenvS, store, ffi, .err (.raise subExnV),
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hneg,
                hget, readIndexed, boundsFailure]
            · exact opTypeV_subExn hok.2.2.1
          | some x =>
            refine ⟨tenvS, store, ffi, .val x,
              storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
            · rw [hvs]
              simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hneg,
                hget, readIndexed]
            · have hmem : x ∈ items := by
                obtain ⟨hidx, hEq⟩ := List.getElem?_eq_some_iff.mp hget
                have hx := List.getElem_mem hidx
                rw [hEq] at hx
                exact hx
              exact hforall x hmem
      | cons _ _ => simp [typeOp] at htop

/-- Break down the `typeOp` premise for list append. -/
private theorem typeOp_listAppend (ts : List SemanticT) (t : SemanticT) :
    typeOp .listAppend ts t ↔
      ∃ (τ : SemanticT) (ctor : TypeIdent),
        ts = [.app [τ] ctor, .app [τ] ctor] ∧ ctor = TlistNum ∧
          t = .app [τ] ctor := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons t2 rest2 =>
      cases rest2 with
      | nil =>
        cases t1 with
        | app ts1 ctor =>
          cases ts1 with
          | nil => simp [typeOp]
          | cons τ rest1 =>
            cases rest1 with
            | nil =>
              cases t2 with
              | app ts2 ctor2 =>
                cases ts2 with
                | nil => simp [typeOp]
                | cons τ2 rest2' =>
                  cases rest2' with
                  | nil =>
                    simp [typeOp]
                    constructor
                    · intro h
                      aesop
                    · intro h
                      aesop
                  | cons _ _ => simp [typeOp]
              | _ => simp [typeOp]
            | cons _ _ => simp [typeOp]
        | _ => simp [typeOp]
      | cons _ _ => simp [typeOp]

/-- List append preserves source typing. -/
theorem opTypeSound_listAppend {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .listAppend ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .listAppend vs t := by
  rw [typeOp_listAppend] at htop
  obtain ⟨τ, ctor, rfl, rfl, rfl⟩ := htop
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
  obtain ⟨xs, hvl1, _, _, _⟩ :=
    hasListsValueToList ctMap 0 tenvS τ v1 ⟨hok.1, hok.2.2.2, hv1⟩
  obtain ⟨ys, hvl2, _, _, _⟩ :=
    hasListsValueToList ctMap 0 tenvS τ v2 ⟨hok.1, hok.2.2.2, hv2⟩
  have hlx := typeV_listToValue v1 xs (Tlist τ) 0 ctMap tenvS ⟨hv1, hvl1⟩
  have hly := typeV_listToValue v2 ys (Tlist τ) 0 ctMap tenvS ⟨hv2, hvl2⟩
  have hres := typeV_listToValue_append ctMap tenvS xs ys τ
    ⟨hok.2.2.2, hlx, hly⟩
  refine ⟨tenvS, store, ffi, .val (listToValue (xs ++ ys)),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, doAppNumericCore, doAppBasic, hvl1, hvl2]
  · simpa [Tlist] using hres

/-- FFI calls preserve source typing. -/
theorem opTypeSound_ffi {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ) (name : MlString)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp (.ffi name) ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi (.ffi name) vs t := by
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
        obtain ⟨conf, hvw1⟩ := opTypeV_string_shape hok.1 hv1
        obtain ⟨n, bytes, hvw2, hstore, hlookup⟩ :=
          opTypeV_aw8_shape hok.1 hts hv2
        cases hcall : callFFIHOL ffi (.extCall name) conf.explode bytes with
        | final event =>
          refine ⟨tenvS, store, ffi, .err (.abort (.ffiError event)),
            storeTypeExtension_refl tenvS, hts, ?_, trivial⟩
          rw [hvs]
          simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hstore, hcall]
        | ret newFfi bytes' =>
          obtain ⟨store', hassign, hstoreType⟩ :=
            storeAssign_type_sound ctMap tenvS store
              (.w8array bytes') .w8arrayT n
              ⟨hts, hlookup, by simp [typeSv]⟩
          refine ⟨tenvS, store', newFfi, .val (.conv none []),
            storeTypeExtension_refl tenvS, hstoreType, ?_, ?_⟩
          · rw [hvs]
            simp [doApp, doAppNumericCore, doAppBasic, hvw1, hvw2, hstore,
              hcall, hassign]
          · exact TypeV.tuple 0 ctMap tenvS [] [] (TypeVList.nil 0 ctMap tenvS)
      | cons _ _ => simp [typeOp] at htop

end Flapjack.TypeSound
