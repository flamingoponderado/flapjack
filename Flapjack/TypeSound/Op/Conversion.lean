module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! Primitive conversion source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Break down the `typeOp` premise for a primitive conversion. -/
private theorem typeOp_fromTo (fromTy toTy : PrimType)
    (ts : List SemanticT) (t : SemanticT) :
    typeOp (.fromTo fromTy toTy) ts t ↔
      ∃ t1, ts = [t1] ∧
        (t1 = typeOf fromTy ∧ t = typeOf toTy ∧ supportedConversion fromTy toTy = true) := by
  cases ts with
  | nil => simp [typeOp]
  | cons t1 rest =>
    cases rest with
    | nil => simp [typeOp]
    | cons _ _ => simp [typeOp]

/-- A supported primitive conversion returns a typed value or the character exception. -/
private theorem doConversion_supported_typed {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value} {fromTy toTy : PrimType}
    (hok : ctMapOk ctMap) (hexns : ctMapHasExns ctMap)
    (hsupp : supportedConversion fromTy toTy = true)
    (hv : TypeV tvs ctMap tenvS v (typeOf fromTy)) :
    ∃ res, doConversion v fromTy toTy = some res ∧
      (match res with
       | .inr value => TypeV tvs ctMap tenvS value (typeOf toTy)
       | .inl e => TypeV tvs ctMap tenvS e Texn) := by
  cases fromTy with
  | boolT => simp [supportedConversion] at hsupp
  | strT => simp [supportedConversion] at hsupp
  | intT =>
    cases toTy with
    | wordT w =>
      cases w with
      | w8 =>
        obtain ⟨a, hva⟩ := opTypeV_int_shape hok hv
        refine ⟨.inr (.litv (.word8 (BitVec.ofInt 8 a))), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.word8Lit tvs ctMap tenvS _
      | w64 =>
        obtain ⟨a, hva⟩ := opTypeV_int_shape hok hv
        refine ⟨.inr (.litv (.word64 (BitVec.ofInt 64 a))), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.word64Lit tvs ctMap tenvS _
    | charT =>
      obtain ⟨a, hva⟩ := opTypeV_int_shape hok hv
      by_cases hbad : a < 0 ∨ a > 255
      · refine ⟨.inl chrExnV, ?_, ?_⟩
        · simp [doConversion, hva, hbad]
        · exact opTypeV_chrExn hexns
      · refine ⟨.inr (.litv (.char (BitVec.ofNat 8 a.natAbs))), ?_, ?_⟩
        · simp [doConversion, hva, hbad]
        · exact TypeV.charLit tvs ctMap tenvS _
    | boolT => simp [supportedConversion] at hsupp
    | intT => simp [supportedConversion] at hsupp
    | strT => simp [supportedConversion] at hsupp
    | float64T => simp [supportedConversion] at hsupp
  | charT =>
    cases toTy with
    | intT =>
      obtain ⟨a, hva⟩ := opTypeV_char_shape hok hv
      refine ⟨.inr (.litv (.intLit a.toNat)), ?_, ?_⟩
      · simp [doConversion, hva]
      · exact TypeV.intLit tvs ctMap tenvS _
    | wordT w =>
      cases w with
      | w8 =>
        obtain ⟨a, hva⟩ := opTypeV_char_shape hok hv
        refine ⟨.inr (.litv (.word8 (charToWord8 a))), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.word8Lit tvs ctMap tenvS _
      | w64 => simp [supportedConversion] at hsupp
    | boolT => simp [supportedConversion] at hsupp
    | charT => simp [supportedConversion] at hsupp
    | strT => simp [supportedConversion] at hsupp
    | float64T => simp [supportedConversion] at hsupp
  | wordT w =>
    cases w with
    | w8 =>
      cases toTy with
      | intT =>
        obtain ⟨a, hva⟩ := opTypeV_word8_shape hok hv
        refine ⟨.inr (.litv (.intLit a.toNat)), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.intLit tvs ctMap tenvS _
      | charT =>
        obtain ⟨a, hva⟩ := opTypeV_word8_shape hok hv
        refine ⟨.inr (.litv (.char (word8ToChar a))), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.charLit tvs ctMap tenvS _
      | boolT => simp [supportedConversion] at hsupp
      | strT => simp [supportedConversion] at hsupp
      | float64T => simp [supportedConversion] at hsupp
      | wordT w =>
        cases w with
        | w8 => simp [supportedConversion] at hsupp
        | w64 => simp [supportedConversion] at hsupp
    | w64 =>
      cases toTy with
      | intT =>
        obtain ⟨a, hva⟩ := opTypeV_word64_shape hok hv
        refine ⟨.inr (.litv (.intLit a.toNat)), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.intLit tvs ctMap tenvS _
      | float64T =>
        obtain ⟨a, hva⟩ := opTypeV_word64_shape hok hv
        refine ⟨.inr (.litv (.float64 a)), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.float64Lit tvs ctMap tenvS _
      | boolT => simp [supportedConversion] at hsupp
      | charT => simp [supportedConversion] at hsupp
      | strT => simp [supportedConversion] at hsupp
      | wordT w =>
        cases w with
        | w8 => simp [supportedConversion] at hsupp
        | w64 => simp [supportedConversion] at hsupp
  | float64T =>
    cases toTy with
    | wordT w =>
      cases w with
      | w8 => simp [supportedConversion] at hsupp
      | w64 =>
        obtain ⟨a, hva⟩ := opTypeV_double_shape hok hv
        refine ⟨.inr (.litv (.word64 a)), ?_, ?_⟩
        · simp [doConversion, hva]
        · exact TypeV.word64Lit tvs ctMap tenvS _
    | boolT => simp [supportedConversion] at hsupp
    | intT => simp [supportedConversion] at hsupp
    | charT => simp [supportedConversion] at hsupp
    | strT => simp [supportedConversion] at hsupp
    | float64T => simp [supportedConversion] at hsupp

/-- Primitive conversions preserve source typing. -/
theorem opTypeSound_fromTo {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ) (fromTy toTy : PrimType)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp (.fromTo fromTy toTy) ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi (.fromTo fromTy toTy) vs t := by
  rw [typeOp_fromTo] at htop
  obtain ⟨t1, rfl, ht1, ht, hsupp⟩ := htop
  subst ht1
  subst ht
  have hrel' := forall₂_reverse_target hrel
  obtain ⟨v, hvs, hv⟩ := forall₂_singleton hrel'
  have hcheck := opTypeV_checkType_typeOf hok.1 hok.2.1 hv
  obtain ⟨res, hdo, hres⟩ :=
    doConversion_supported_typed hok.1 hok.2.2.1 hsupp hv
  cases res with
  | inr value =>
    refine ⟨tenvS, store, ffi, .val value,
      storeTypeExtension_refl tenvS, hts, ?_, hres⟩
    rw [hvs]
    simp [doApp, hcheck, hdo]
  | inl e =>
    refine ⟨tenvS, store, ffi, .err (.raise e),
      storeTypeExtension_refl tenvS, hts, ?_, hres⟩
    rw [hvs]
    simp [doApp, hcheck, hdo]

end Flapjack.TypeSound
