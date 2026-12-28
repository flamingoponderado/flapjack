module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! Equality and comparison source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Break down the `typeOp` premise for equality. -/
private theorem typeOp_equality (ts : List SemanticT) (t : SemanticT) :
    typeOp .equality ts t ↔
      ∃ t1 t2, ts = [t1, t2] ∧ (t1 = t2 ∧ t = Tbool) := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons t2 rest2 =>
      cases rest2 with
      | nil => simp [typeOp, eq_comm]
      | cons _ _ => simp [typeOp]

/-- Equality comparison preserves source typing. -/
theorem opTypeSound_equality {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp .equality ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi .equality vs t := by
  rw [typeOp_equality] at htop
  obtain ⟨t1, t2, rfl, h12, rfl⟩ := htop
  subst h12
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
  have hne : doEq v1 v2 ≠ .typeError :=
    (eqSameType (α := Unit) (β := Unit)).1 v1 v2 0 ctMap () tenvS t1
      ⟨hok.1, hv1, hv2⟩
  cases hdoeq : doEq v1 v2 with
  | typeError => exact (hne hdoeq).elim
  | val b =>
    refine ⟨tenvS, store, ffi, .val (boolValue b),
      storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
    · rw [hvs]
      simp [doApp, doAppNumericCore, doAppBasic, hdoeq]
    · exact typeV_boolValue ctMap 0 tenvS b hok.2.1

/-- Break down the `typeOp` premise for a test. -/
private theorem typeOp_test (test : Test) (ty : PrimType)
    (ts : List SemanticT) (t : SemanticT) :
    typeOp (.test test ty) ts t ↔
      ∃ t1 t2, ts = [t1, t2] ∧
        (t1 = t2 ∧ t = Tbool ∧ t1 = typeOf ty ∧ supportedTest test ty = true) := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons t2 rest2 =>
      cases rest2 with
      | nil =>
        simp [typeOp]
        constructor
        · rintro ⟨h12, ht, hty, hs⟩
          subst h12
          exact ⟨⟨hty, hty⟩, ht, hs⟩
        · rintro ⟨⟨hty1, hty2⟩, ht, hs⟩
          exact ⟨hty1.trans hty2.symm, ht, hty1, hs⟩
      | cons _ _ => simp [typeOp]

/-- A supported test always returns a Boolean comparison value. -/
private theorem doTest_val_of_supported {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {test : Test} {ty : PrimType}
    {v1 v2 : Value}
    (hok : ctMapOk ctMap) (hbools : ctMapHasBools ctMap)
    (hsupp : supportedTest test ty = true)
    (hv1 : TypeV tvs ctMap tenvS v1 (typeOf ty))
    (hv2 : TypeV tvs ctMap tenvS v2 (typeOf ty)) :
    ∃ b, doTest test ty v1 v2 = .val b := by
  cases test with
  | equal =>
    cases ty with
    | float64T =>
      obtain ⟨a, hva⟩ := opTypeV_double_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_double_shape hok hv2
      refine ⟨fpSemFpCmpComp .equal a b, ?_⟩
      rw [hva, hvb]
      simp [doTest, checkType]
    | boolT =>
      have hct1 := opTypeV_checkType_typeOf hok hbools hv1
      have hct2 := opTypeV_checkType_typeOf hok hbools hv2
      have hne : doEq v1 v2 ≠ .typeError :=
        (eqSameType (α := Unit) (β := Unit)).1 v1 v2 tvs ctMap () tenvS
          (typeOf .boolT) ⟨hok, hv1, hv2⟩
      cases hdoeq : doEq v1 v2 with
      | typeError => exact (hne hdoeq).elim
      | val b => exact ⟨b, by simp [doTest, hct1, hct2, hdoeq]⟩
    | intT =>
      have hct1 := opTypeV_checkType_typeOf hok hbools hv1
      have hct2 := opTypeV_checkType_typeOf hok hbools hv2
      have hne : doEq v1 v2 ≠ .typeError :=
        (eqSameType (α := Unit) (β := Unit)).1 v1 v2 tvs ctMap () tenvS
          (typeOf .intT) ⟨hok, hv1, hv2⟩
      cases hdoeq : doEq v1 v2 with
      | typeError => exact (hne hdoeq).elim
      | val b => exact ⟨b, by simp [doTest, hct1, hct2, hdoeq]⟩
    | charT =>
      have hct1 := opTypeV_checkType_typeOf hok hbools hv1
      have hct2 := opTypeV_checkType_typeOf hok hbools hv2
      have hne : doEq v1 v2 ≠ .typeError :=
        (eqSameType (α := Unit) (β := Unit)).1 v1 v2 tvs ctMap () tenvS
          (typeOf .charT) ⟨hok, hv1, hv2⟩
      cases hdoeq : doEq v1 v2 with
      | typeError => exact (hne hdoeq).elim
      | val b => exact ⟨b, by simp [doTest, hct1, hct2, hdoeq]⟩
    | strT =>
      have hct1 := opTypeV_checkType_typeOf hok hbools hv1
      have hct2 := opTypeV_checkType_typeOf hok hbools hv2
      have hne : doEq v1 v2 ≠ .typeError :=
        (eqSameType (α := Unit) (β := Unit)).1 v1 v2 tvs ctMap () tenvS
          (typeOf .strT) ⟨hok, hv1, hv2⟩
      cases hdoeq : doEq v1 v2 with
      | typeError => exact (hne hdoeq).elim
      | val b => exact ⟨b, by simp [doTest, hct1, hct2, hdoeq]⟩
    | wordT w =>
      cases w with
      | w8 =>
        have hct1 := opTypeV_checkType_typeOf hok hbools hv1
        have hct2 := opTypeV_checkType_typeOf hok hbools hv2
        have hne : doEq v1 v2 ≠ .typeError :=
          (eqSameType (α := Unit) (β := Unit)).1 v1 v2 tvs ctMap () tenvS
            (typeOf (.wordT .w8)) ⟨hok, hv1, hv2⟩
        cases hdoeq : doEq v1 v2 with
        | typeError => exact (hne hdoeq).elim
        | val b => exact ⟨b, by simp [doTest, hct1, hct2, hdoeq]⟩
      | w64 =>
        have hct1 := opTypeV_checkType_typeOf hok hbools hv1
        have hct2 := opTypeV_checkType_typeOf hok hbools hv2
        have hne : doEq v1 v2 ≠ .typeError :=
          (eqSameType (α := Unit) (β := Unit)).1 v1 v2 tvs ctMap () tenvS
            (typeOf (.wordT .w64)) ⟨hok, hv1, hv2⟩
        cases hdoeq : doEq v1 v2 with
        | typeError => exact (hne hdoeq).elim
        | val b => exact ⟨b, by simp [doTest, hct1, hct2, hdoeq]⟩
  | compare op =>
    cases ty with
    | boolT => simp [supportedTest] at hsupp
    | intT =>
      obtain ⟨a, hva⟩ := opTypeV_int_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_int_shape hok hv2
      refine ⟨intCmp op a b, ?_⟩
      rw [hva, hvb]
      simp [doTest]
    | charT =>
      obtain ⟨a, hva⟩ := opTypeV_char_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_char_shape hok hv2
      refine ⟨numCmp op a.toNat b.toNat, ?_⟩
      rw [hva, hvb]
      simp [doTest]
    | strT =>
      obtain ⟨a, hva⟩ := opTypeV_string_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_string_shape hok hv2
      refine ⟨strCmp false op a b, ?_⟩
      rw [hva, hvb]
      simp [doTest]
    | wordT w =>
      cases w with
      | w8 =>
        obtain ⟨a, hva⟩ := opTypeV_word8_shape hok hv1
        obtain ⟨b, hvb⟩ := opTypeV_word8_shape hok hv2
        refine ⟨numCmp op a.toNat b.toNat, ?_⟩
        rw [hva, hvb]
        simp [doTest]
      | w64 => simp [supportedTest] at hsupp
    | float64T =>
      obtain ⟨a, hva⟩ := opTypeV_double_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_double_shape hok hv2
      refine ⟨fpSemFpCmp op a b, ?_⟩
      rw [hva, hvb]
      simp [doTest]
  | altCompare op =>
    cases ty with
    | strT =>
      obtain ⟨a, hva⟩ := opTypeV_string_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_string_shape hok hv2
      refine ⟨strCmp true op a b, ?_⟩
      rw [hva, hvb]
      simp [doTest]
    | boolT => simp [supportedTest] at hsupp
    | intT => simp [supportedTest] at hsupp
    | charT => simp [supportedTest] at hsupp
    | wordT w =>
      cases w with
      | w8 => simp [supportedTest] at hsupp
      | w64 => simp [supportedTest] at hsupp
    | float64T => simp [supportedTest] at hsupp

/-- Type tests preserve source typing. -/
theorem opTypeSound_test {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ) (test : Test) (ty : PrimType)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp (.test test ty) ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi (.test test ty) vs t := by
  rw [typeOp_test] at htop
  obtain ⟨t1, t2, rfl, h12, rfl, hty, hsupp⟩ := htop
  subst h12
  subst hty
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v1, v2, hvs, hv1, hv2⟩ := forall₂_pair hrel'
  obtain ⟨b, hdt⟩ := doTest_val_of_supported hok.1 hok.2.1 hsupp hv1 hv2
  refine ⟨tenvS, store, ffi, .val (boolValue b),
    storeTypeExtension_refl tenvS, hts, ?_, ?_⟩
  · rw [hvs]
    simp [doApp, hdt]
  · exact typeV_boolValue ctMap 0 tenvS b hok.2.1

end Flapjack.TypeSound
