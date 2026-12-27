module

public import Flapjack.TypeSound.Op.Common

@[expose] public section

/-! Arithmetic source operator type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- Break down the `typeOp` premise for arithmetic. -/
private theorem typeOp_arith (action : Arith) (ty : PrimType)
    (ts : List SemanticT) (t : SemanticT) :
    typeOp (.arith action ty) ts t ↔
      (∀ arg ∈ ts, arg = typeOf ty) ∧ t = typeOf ty ∧
        supportedArith action ty = some ts.length := by
  simp [typeOp]

/-- A supported arithmetic operation returns a typed value or a typed exception. -/
private theorem doArith_supported_typed {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT}
    (hok : ctMapOk ctMap) (hbools : ctMapHasBools ctMap) (hexns : ctMapHasExns ctMap)
    (action : Arith) (ty : PrimType) (values : List Value) (len : Nat)
    (hsup : supportedArith action ty = some len)
    (hlen : values.length = len)
    (hval : ∀ v ∈ values, TypeV tvs ctMap tenvS v (typeOf ty)) :
    ∃ res, doArith action ty values = some res ∧
      (match res with
       | .inr v => TypeV tvs ctMap tenvS v (typeOf ty)
       | .inl e => TypeV tvs ctMap tenvS e Texn) := by
  cases ty with
  | intT =>
    simp [supportedArith] at hsup
    obtain ⟨hact, hlenEq⟩ := hsup
    have hlen2 : values.length = 2 := by omega
    obtain ⟨v1, v2, hvals⟩ := List.length_eq_two.mp hlen2
    subst hvals
    have hv1 := hval v1 (by simp)
    have hv2 := hval v2 (by simp)
    obtain ⟨a, hva⟩ := opTypeV_int_shape hok hv1
    obtain ⟨b, hvb⟩ := opTypeV_int_shape hok hv2
    rcases hact with rfl | rfl | rfl | rfl | rfl
    · refine ⟨.inr (.litv (.intLit (a + b))), ?_, ?_⟩
      · simp [doArith, hva, hvb]
      · exact TypeV.intLit tvs ctMap tenvS _
    · refine ⟨.inr (.litv (.intLit (a - b))), ?_, ?_⟩
      · simp [doArith, hva, hvb]
      · exact TypeV.intLit tvs ctMap tenvS _
    · refine ⟨.inr (.litv (.intLit (a * b))), ?_, ?_⟩
      · simp [doArith, hva, hvb]
      · exact TypeV.intLit tvs ctMap tenvS _
    · by_cases hb : b = 0
      · refine ⟨.inl divExnV, ?_, ?_⟩
        · simp [doArith, hva, hvb, hb]
        · exact opTypeV_divExn hexns
      · refine ⟨.inr (.litv (.intLit (a.fdiv b))), ?_, ?_⟩
        · simp [doArith, hva, hvb, hb]
        · exact TypeV.intLit tvs ctMap tenvS _
    · by_cases hb : b = 0
      · refine ⟨.inl divExnV, ?_, ?_⟩
        · simp [doArith, hva, hvb, hb]
        · exact opTypeV_divExn hexns
      · refine ⟨.inr (.litv (.intLit (a.fmod b))), ?_, ?_⟩
        · simp [doArith, hva, hvb, hb]
        · exact TypeV.intLit tvs ctMap tenvS _
  | wordT w =>
    cases w with
    | w8 =>
      simp [supportedArith] at hsup
      obtain ⟨hact, hlenEq⟩ := hsup
      have hlen2 : values.length = 2 := by omega
      obtain ⟨v1, v2, hvals⟩ := List.length_eq_two.mp hlen2
      subst hvals
      have hv1 := hval v1 (by simp)
      have hv2 := hval v2 (by simp)
      obtain ⟨a, hva⟩ := opTypeV_word8_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_word8_shape hok hv2
      rcases hact with rfl | rfl | rfl | rfl | rfl
      · refine ⟨.inr (.litv (.word8 (a + b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word8Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word8 (a - b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word8Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word8 (a &&& b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word8Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word8 (a ||| b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word8Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word8 (a ^^^ b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word8Lit tvs ctMap tenvS _
    | w64 =>
      simp [supportedArith] at hsup
      obtain ⟨hact, hlenEq⟩ := hsup
      have hlen2 : values.length = 2 := by omega
      obtain ⟨v1, v2, hvals⟩ := List.length_eq_two.mp hlen2
      subst hvals
      have hv1 := hval v1 (by simp)
      have hv2 := hval v2 (by simp)
      obtain ⟨a, hva⟩ := opTypeV_word64_shape hok hv1
      obtain ⟨b, hvb⟩ := opTypeV_word64_shape hok hv2
      rcases hact with rfl | rfl | rfl | rfl | rfl
      · refine ⟨.inr (.litv (.word64 (a + b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word64Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word64 (a - b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word64Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word64 (a &&& b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word64Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word64 (a ||| b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word64Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.word64 (a ^^^ b))), ?_, ?_⟩
        · simp [doArith, wordArith, hva, hvb]
        · exact TypeV.word64Lit tvs ctMap tenvS _
  | boolT =>
    simp [supportedArith] at hsup
    obtain ⟨hact, hlenEq⟩ := hsup
    subst hact
    have hlen1 : values.length = 1 := by omega
    obtain ⟨v, hvals⟩ := List.length_eq_one_iff.mp hlen1
    subst hvals
    have hv := hval v (by simp)
    obtain ⟨b, hvb⟩ := opTypeV_bool_shape hok hbools hv
    refine ⟨.inr (boolValue (!b)), ?_, ?_⟩
    · rw [hvb]
      simp [doArith, theBoolv_boolValue b]
    · exact typeV_boolValue ctMap tvs tenvS (!b) hbools
  | float64T =>
    simp only [supportedArith] at hsup
    by_cases h1 : action ∈ [Arith.abs, Arith.neg, Arith.sqrt]
    · rw [ite_eq_left h1] at hsup
      simp only [Option.some.injEq] at hsup
      have hlen1 : values.length = 1 := by omega
      obtain ⟨v, hvals⟩ := List.length_eq_one_iff.mp hlen1
      subst hvals
      have hv := hval v (by simp)
      obtain ⟨a, hva⟩ := opTypeV_double_shape hok hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · refine ⟨.inr (.litv (.float64 (holFp64Abs a))), ?_, ?_⟩
        · simp [doArith, hva]
        · exact TypeV.float64Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.float64 (holFp64Negate a))), ?_, ?_⟩
        · simp [doArith, hva]
        · exact TypeV.float64Lit tvs ctMap tenvS _
      · refine ⟨.inr (.litv (.float64 (holFp64Sqrt .roundTiesToEven a))), ?_, ?_⟩
        · simp [doArith, hva]
        · exact TypeV.float64Lit tvs ctMap tenvS _
    · rw [ite_eq_right h1] at hsup
      by_cases h2 : action ∈ [Arith.add, Arith.sub, Arith.mul, Arith.div]
      · rw [ite_eq_left h2] at hsup
        simp only [Option.some.injEq] at hsup
        have hlen2 : values.length = 2 := by omega
        obtain ⟨v1, v2, hvals⟩ := List.length_eq_two.mp hlen2
        subst hvals
        have hv1 := hval v1 (by simp)
        have hv2 := hval v2 (by simp)
        obtain ⟨a, hva⟩ := opTypeV_double_shape hok hv1
        obtain ⟨b, hvb⟩ := opTypeV_double_shape hok hv2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · refine ⟨.inr (.litv (.float64 (holFp64Add .roundTiesToEven a b))), ?_, ?_⟩
          · simp [doArith, hva, hvb]
          · exact TypeV.float64Lit tvs ctMap tenvS _
        · refine ⟨.inr (.litv (.float64 (holFp64Sub .roundTiesToEven a b))), ?_, ?_⟩
          · simp [doArith, hva, hvb]
          · exact TypeV.float64Lit tvs ctMap tenvS _
        · refine ⟨.inr (.litv (.float64 (holFp64Mul .roundTiesToEven a b))), ?_, ?_⟩
          · simp [doArith, hva, hvb]
          · exact TypeV.float64Lit tvs ctMap tenvS _
        · refine ⟨.inr (.litv (.float64 (holFp64Div .roundTiesToEven a b))), ?_, ?_⟩
          · simp [doArith, hva, hvb]
          · exact TypeV.float64Lit tvs ctMap tenvS _
      · rw [ite_eq_right h2] at hsup
        by_cases h3 : (action == Arith.fma) = true
        · rw [ite_eq_left h3] at hsup
          have hact : action = .fma := beq_iff_eq.mp h3
          subst hact
          simp only [Option.some.injEq] at hsup
          have hlen3 : values.length = 3 := by omega
          obtain ⟨v1, v2, v3, hvals⟩ := List.length_eq_three.mp hlen3
          subst hvals
          have hv1 := hval v1 (by simp)
          have hv2 := hval v2 (by simp)
          have hv3 := hval v3 (by simp)
          obtain ⟨a, hva⟩ := opTypeV_double_shape hok hv1
          obtain ⟨b, hvb⟩ := opTypeV_double_shape hok hv2
          obtain ⟨c, hvc⟩ := opTypeV_double_shape hok hv3
          refine ⟨.inr (.litv (.float64 (holFp64MulAdd .roundTiesToEven b c a))),
            ?_, ?_⟩
          · simp [doArith, hva, hvb, hvc]
          · exact TypeV.float64Lit tvs ctMap tenvS _
        · rw [ite_eq_right h3] at hsup
          simp at hsup
  | charT => simp [supportedArith] at hsup
  | strT => simp [supportedArith] at hsup

/-- Arithmetic operations preserve source typing. -/
theorem opTypeSound_arith {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value)
    (ts : List SemanticT) (t : SemanticT) (store : Store Value)
    (ffi : HolFfiState σ) (action : Arith) (ty : PrimType)
    (hok : goodCtMap ctMap) (hts : typeS ctMap store tenvS)
    (htop : typeOp (.arith action ty) ts t)
    (hrel : List.Forall₂ (TypeV 0 ctMap tenvS) vs ts.reverse) :
    OpResult ctMap tenvS store ffi (.arith action ty) vs t := by
  rw [typeOp_arith] at htop
  obtain ⟨hargs, ht, hsup⟩ := htop
  subst ht
  have hrel' := forall₂_reverse_target hrel
  have hlen : vs.reverse.length = ts.length := List.Forall₂.length_eq hrel'
  have htsRep : ts = List.replicate ts.length (typeOf ty) :=
    List.eq_replicate_length.mpr hargs
  have hrelRep : List.Forall₂ (TypeV 0 ctMap tenvS) vs.reverse
      (List.replicate vs.reverse.length (typeOf ty)) := by
    rw [htsRep] at hrel'
    simpa [hlen] using hrel'
  have hforall := (everyListRel 0 ctMap tenvS (typeOf ty) vs.reverse).mpr hrelRep
  have hval : ∀ v ∈ vs.reverse, TypeV 0 ctMap tenvS v (typeOf ty) :=
    List.forall_iff_forall_mem.mp hforall
  have hallCheck : vs.reverse.all (checkType ty) = true :=
    List.all_eq_true.mpr fun v hv =>
      opTypeV_checkType_typeOf hok.1 hok.2.1 (hval v hv)
  obtain ⟨res, hdo, hres⟩ :=
    doArith_supported_typed hok.1 hok.2.1 hok.2.2.1 action ty vs.reverse
      ts.length hsup hlen hval
  cases res with
  | inr v =>
    refine ⟨tenvS, store, ffi, .val v,
      storeTypeExtension_refl tenvS, hts, ?_, hres⟩
    simp [doApp, hallCheck, hdo]
  | inl e =>
    refine ⟨tenvS, store, ffi, .err (.raise e),
      storeTypeExtension_refl tenvS, hts, ?_, hres⟩
    simp [doApp, hallCheck, hdo]

end Flapjack.TypeSound
