module

public import Flapjack.TypeSound.Decs.Common
public import Flapjack.TypeSound.BuildTdefs
public import Flapjack.TypeSysProps.CtMapOk
public import Flapjack.TypeSysProps.Constructor
public import Flapjack.FiniteMap.AlistExact

@[expose] public section

/-! Source datatype declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps

private abbrev DtypeEntry := List MlString × List SemanticT × TypeIdent

private theorem dtypeAlistToFmapLookup (entries : List (Stamp × DtypeEntry))
    (key : Stamp) :
    (HolFiniteMapExact.alistToFmap entries).lookup key = holALookup entries key := by
  induction entries with
  | nil => simp [HolFiniteMapExact.alistToFmap, holALookup]
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases hk : key = k
    · rw [hk]
      rw [HolFiniteMapExact.lookup_alistToFmap_head (k, v) rest]
      simp [holALookup]
    · rw [HolFiniteMapExact.lookup_alistToFmap_tail (k, v) rest key hk]
      simpa [holALookup, hk] using ih

private theorem dtypeAlistToFmapEqUpdateListEq (entries : List (Stamp × DtypeEntry)) :
    HolFiniteMapExact.alistToFmap entries =
      HolFiniteMapExact.empty.updateListEq entries.reverse := by
  apply HolFiniteMapExact.ext_lookup
  intro key
  rw [dtypeAlistToFmapLookup]
  cases h : holALookup entries key with
  | some v =>
    symm
    exact (HolFiniteMapExact.lookup_updateListEq_some key
      (HolFiniteMapExact.empty : HolFiniteMapExact Stamp DtypeEntry)
      entries.reverse v).2 (Or.inl (by simpa using h))
  | none =>
    symm
    exact (HolFiniteMapExact.lookup_updateListEq_none key
      (HolFiniteMapExact.empty : HolFiniteMapExact Stamp DtypeEntry)
      entries.reverse).2 ⟨rfl, (holALookup_reverse_none entries key).mpr h⟩

private theorem dtypeNewMapMem (tenvT : TenvAbbrev) (next : Nat)
    (defs : TypeDef) (ids : List TypeIdent) {stamp : Stamp} {x : DtypeEntry}
    (h : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup stamp = some x) :
    (stamp, x) ∈ typeDefToCtMap tenvT next defs ids :=
  HolFiniteMapExact.lookup_alistToFmap_mem
    (typeDefToCtMap tenvT next defs ids) stamp x h

private theorem dtypeNewMapTypeStampNoneOfOld {σ : Type}
    {st : State σ} {ctMap : HolFiniteMapExact Stamp DtypeEntry}
    {typeIds : TypeIdent → Prop}
    (hcons : consistentCtMap st typeIds ctMap)
    (tenvT : TenvAbbrev) (defs : TypeDef) (ids : List TypeIdent)
    (hlen : defs.length = ids.length)
    {cn : ConN} {i : Nat}
    (hOld : ∃ cn0, ctMap.lookup (Stamp.typeStamp cn0 i) ≠ none) :
    (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).lookup
        (Stamp.typeStamp cn i) = none := by
  cases hlook : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).lookup
        (Stamp.typeStamp cn i) with
  | none => rfl
  | some x =>
    have hmem := dtypeNewMapMem tenvT st.nextTypeStamp defs ids hlook
    obtain ⟨cn', i', hstamp, hge, _⟩ := mem_typeDefToCtMap tenvT st.nextTypeStamp
      defs ids (Stamp.typeStamp cn i) x hmem hlen
    have hi : i = i' := by
      cases hstamp
      rfl
    obtain ⟨cn0, hold⟩ := hOld
    have hlt : i < st.nextTypeStamp := (hcons.2 cn0 i).1 hold
    omega

private theorem dtypeNewMapExnNone (tenvT : TenvAbbrev) (next : Nat)
    (defs : TypeDef) (ids : List TypeIdent) (hlen : defs.length = ids.length)
    (k : Nat) :
    (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup (Stamp.exnStamp k) = none := by
  cases hlook : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup (Stamp.exnStamp k) with
  | none => rfl
  | some x =>
    have hmem := dtypeNewMapMem tenvT next defs ids hlook
    obtain ⟨cn, i, hstamp, _, _⟩ := mem_typeDefToCtMap tenvT next defs ids
      (Stamp.exnStamp k) x hmem hlen
    cases hstamp

private theorem dtypeNewMapDisjoint {σ : Type}
    {st : State σ} {ctMap : HolFiniteMapExact Stamp DtypeEntry}
    {typeIds : TypeIdent → Prop}
    (hcons : consistentCtMap st typeIds ctMap)
    (tenvT : TenvAbbrev) (defs : TypeDef) (ids : List TypeIdent)
    (hlen : defs.length = ids.length) :
    ∀ stamp, (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).lookup stamp ≠ none →
        ctMap.lookup stamp ≠ none → False := by
  intro stamp hnew hold
  cases hlook : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).lookup stamp with
  | none => exact hnew hlook
  | some x =>
    have hmem := dtypeNewMapMem tenvT st.nextTypeStamp defs ids hlook
    obtain ⟨cn, i, hstamp, hge, _⟩ := mem_typeDefToCtMap tenvT st.nextTypeStamp
      defs ids stamp x hmem hlen
    subst hstamp
    cases holdLook : ctMap.lookup (Stamp.typeStamp cn i) with
    | none => exact hold holdLook
    | some y =>
      have hold : ctMap.lookup (Stamp.typeStamp cn i) ≠ none := by
        rw [holdLook]
        simp
      have hi : i < st.nextTypeStamp := (hcons.2 cn i).1 hold
      omega

private theorem dtypeRangeDisjoint {σ : Type}
    {st : State σ} {ctMap : HolFiniteMapExact Stamp DtypeEntry}
    {typeIds : TypeIdent → Prop}
    (hcons : consistentCtMap st typeIds ctMap)
    (tenvT : TenvAbbrev) (defs : TypeDef) (ids : List TypeIdent)
    (_hlen : defs.length = ids.length)
    (hidsType : ∀ id : TypeIdent, typeIds id ↔ id ∈ ids) :
    holDisjoint
      (holFrange (composeFun (fun p : DtypeEntry => p.2.2)
        (HolFiniteMapExact.alistToFmap
          (typeDefToCtMap tenvT st.nextTypeStamp defs ids))))
      (holFrange (composeFun (fun p : DtypeEntry => p.2.2) ctMap)) := by
  rw [inDisjoint]
  rintro ⟨ti, hnewRange, holdRange⟩
  rw [inFrangeFlookup] at hnewRange holdRange
  obtain ⟨stampN, hlookN⟩ := hnewRange
  rw [holFmapComp_lookup] at hlookN
  cases hnewLook : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).lookup stampN with
  | none =>
    rw [hnewLook] at hlookN
    simp at hlookN
  | some entryN =>
    rw [hnewLook] at hlookN
    simp only [Option.map_some, Option.some.injEq] at hlookN
    have hmem := dtypeNewMapMem tenvT st.nextTypeStamp defs ids hnewLook
    have hidMem : entryN.2.2 ∈ ids :=
      mem_typeDefToCtMap_id tenvT st.nextTypeStamp defs ids stampN entryN hmem
    have htiMem : ti ∈ ids := by
      rw [← hlookN]
      exact hidMem
    obtain ⟨stampO, hlookO⟩ := holdRange
    rw [holFmapComp_lookup] at hlookO
    cases holdLook : ctMap.lookup stampO with
    | none =>
      rw [holdLook] at hlookO
      simp at hlookO
    | some entryO =>
      rw [holdLook] at hlookO
      simp only [Option.map_some, Option.some.injEq] at hlookO
      obtain ⟨a, rest⟩ := entryO
      obtain ⟨b, c⟩ := rest
      have hc : c = ti := hlookO
      have hOldMem : ∃ stamp a b, ctMap.lookup stamp = some (a, b, ti) := by
        refine ⟨stampO, a, b, ?_⟩
        rw [holdLook]
        simp [hc]
      exact (hcons.1 ti ((hidsType ti).mpr htiMem)) hOldMem

private theorem dtypeUnionHasBools {σ : Type}
    {st : State σ} {ctMap : HolFiniteMapExact Stamp DtypeEntry}
    {typeIds : TypeIdent → Prop}
    (hcons : consistentCtMap st typeIds ctMap)
    (tenvT : TenvAbbrev) (defs : TypeDef) (ids : List TypeIdent)
    (hlen : defs.length = ids.length)
    (hgood : ctMapHasBools ctMap) :
    ctMapHasBools
      ((HolFiniteMapExact.alistToFmap
        (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).union ctMap) := by
  obtain ⟨hb1, hb2, hb3⟩ := hgood
  have hb1Nonzero : ctMap.lookup (Stamp.typeStamp (ofString "True") boolTypeNum) ≠ none := by
    rw [hb1]
    simp
  have hOld : ∃ cn0, ctMap.lookup (Stamp.typeStamp cn0 boolTypeNum) ≠ none :=
    ⟨ofString "True", hb1Nonzero⟩
  refine ⟨?_, ?_, ?_⟩
  · have hnone := dtypeNewMapTypeStampNoneOfOld hcons tenvT defs ids hlen
      (cn := ofString "True") hOld
    simpa [HolFiniteMapExact.lookup_union, hnone] using hb1
  · have hnone := dtypeNewMapTypeStampNoneOfOld hcons tenvT defs ids hlen
      (cn := ofString "False") hOld
    simpa [HolFiniteMapExact.lookup_union, hnone] using hb2
  · intro cn hne
    have hnone := dtypeNewMapTypeStampNoneOfOld hcons tenvT defs ids hlen
      (cn := cn) hOld
    simp [HolFiniteMapExact.lookup_union, hnone, hb3 cn hne]

private theorem dtypeUnionHasLists {σ : Type}
    {st : State σ} {ctMap : HolFiniteMapExact Stamp DtypeEntry}
    {typeIds : TypeIdent → Prop}
    (hcons : consistentCtMap st typeIds ctMap)
    (tenvT : TenvAbbrev) (defs : TypeDef) (ids : List TypeIdent)
    (hlen : defs.length = ids.length)
    (hgood : ctMapHasLists ctMap) :
    ctMapHasLists
      ((HolFiniteMapExact.alistToFmap
        (typeDefToCtMap tenvT st.nextTypeStamp defs ids)).union ctMap) := by
  obtain ⟨hl1, hl2, hl3⟩ := hgood
  have hl1Nonzero : ctMap.lookup (Stamp.typeStamp (ofString "[]") listTypeNum) ≠ none := by
    rw [hl1]
    simp
  have hOld : ∃ cn0, ctMap.lookup (Stamp.typeStamp cn0 listTypeNum) ≠ none :=
    ⟨ofString "[]", hl1Nonzero⟩
  refine ⟨?_, ?_, ?_⟩
  · have hnone := dtypeNewMapTypeStampNoneOfOld hcons tenvT defs ids hlen
      (cn := ofString "[]") hOld
    simpa [HolFiniteMapExact.lookup_union, hnone] using hl1
  · have hnone := dtypeNewMapTypeStampNoneOfOld hcons tenvT defs ids hlen
      (cn := ofString "::") hOld
    simpa [HolFiniteMapExact.lookup_union, hnone] using hl2
  · intro cn hne
    have hnone := dtypeNewMapTypeStampNoneOfOld hcons tenvT defs ids hlen
      (cn := cn) hOld
    simp [HolFiniteMapExact.lookup_union, hnone, hl3 cn hne]

private theorem dtypeUnionHasExns (tenvT : TenvAbbrev) (next : Nat)
    (defs : TypeDef) (ids : List TypeIdent) (hlen : defs.length = ids.length)
    (ctMap : HolFiniteMapExact Stamp DtypeEntry)
    (hgood : ctMapHasExns ctMap) :
    ctMapHasExns
      ((HolFiniteMapExact.alistToFmap
        (typeDefToCtMap tenvT next defs ids)).union ctMap) := by
  obtain ⟨he1, he2, he3, he4⟩ := hgood
  have hnone : ∀ k : Nat, (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup (Stamp.exnStamp k) = none :=
    fun k => dtypeNewMapExnNone tenvT next defs ids hlen k
  have hbind : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup bindStamp = none := by
    simpa [bindStamp] using hnone 0
  have hchr : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup chrStamp = none := by
    simpa [chrStamp] using hnone 1
  have hdiv : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup divStamp = none := by
    simpa [divStamp] using hnone 2
  have hsub : (HolFiniteMapExact.alistToFmap
      (typeDefToCtMap tenvT next defs ids)).lookup subscriptStamp = none := by
    simpa [subscriptStamp] using hnone 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [HolFiniteMapExact.lookup_union, hbind] using he1
  · simpa [HolFiniteMapExact.lookup_union, hchr] using he2
  · simpa [HolFiniteMapExact.lookup_union, hdiv] using he3
  · simpa [HolFiniteMapExact.lookup_union, hsub] using he4

/-- A datatype declaration preserves the type-soundness invariant. -/
theorem noCheck_dtype {σ : Type} (st : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (defs : TypeDef) :
    NoCheckSound st env [.dtype loc defs] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dtype loc defs) tids tenv' :=
    (typeDsSing false tenv (.dtype loc defs) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dtype loc defs) tids tenv' ⟨typedD, htenvOk⟩
  cases typedD with
  | datatype _ _ ids newTypes _ distinct fresh valid arity typesEq =>
    let tenvT : TenvAbbrev := nsAppend newTypes tenv.t
    let newMap : HolFiniteMapExact Stamp DtypeEntry :=
      HolFiniteMapExact.alistToFmap (typeDefToCtMap tenvT st.nextTypeStamp defs ids)
    let ctMapImpl : HolFiniteMapExact Stamp DtypeEntry := newMap.union ctMap
    have hdupAll : defs.all checkDupCtors = true := by
      rw [List.all_eq_true]
      intro entry hentry
      exact checkCtorTenvDups tenvT defs valid entry hentry
    simp only [evaluateDecs, hdupAll, ite_true] at hrun
    obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
    subst st'
    have hr' : r = .val
        { v := nsEmpty, c := buildTdefs st.nextTypeStamp defs } := hr.symm
    clear hrun hr
    subst r
    have hdisj : ∀ stamp, newMap.lookup stamp ≠ none →
        ctMap.lookup stamp ≠ none → False := by
      intro stamp hnew hold
      exact dtypeNewMapDisjoint hcons tenvT defs ids arity.symm stamp hnew hold
    have hweak : weakCT ctMapImpl ctMap :=
      disjointEnv_weakCT ctMap newMap hdisj
    have hctEq : ctMapImpl = ctMap.updateListEq
        (typeDefToCtMap tenvT st.nextTypeStamp defs ids).reverse := by
      dsimp only [ctMapImpl, newMap]
      exact HolFiniteMapExact.union_alistToFmap
        (typeDefToCtMap tenvT st.nextTypeStamp defs ids) ctMap
    have hrange : (ctMapTypeIds ctMapImpl \ ctMapTypeIds ctMap) ⊆
        ((fun id => id ∈ ids : TypeIds) : Set Nat) := by
      intro id hid
      rw [Set.mem_sdiff] at hid
      have hidNew : id ∈ ctMapTypeIds ctMapImpl := hid.1
      have hidOld : id ∉ ctMapTypeIds ctMap := hid.2
      rw [memCtMapTypeIds] at hidNew
      obtain ⟨stamp, tvs', ts', hlookImpl⟩ := hidNew
      change ctMapImpl.lookup stamp = some (tvs', ts', id) at hlookImpl
      dsimp only [ctMapImpl] at hlookImpl
      rw [HolFiniteMapExact.lookup_union] at hlookImpl
      cases hnew : newMap.lookup stamp with
      | none =>
        rw [hnew] at hlookImpl
        exact (hidOld ((memCtMapTypeIds).mpr ⟨stamp, tvs', ts', hlookImpl⟩)).elim
      | some x =>
        rw [hnew] at hlookImpl
        simp only [Option.some.injEq] at hlookImpl
        have hmem := dtypeNewMapMem tenvT st.nextTypeStamp defs ids hnew
        have hmemId : x.2.2 ∈ ids :=
          mem_typeDefToCtMap_id tenvT st.nextTypeStamp defs ids stamp x hmem
        have hidEq : id = x.2.2 :=
          (congrArg (fun p : DtypeEntry => p.2.2) hlookImpl).symm
        rw [hidEq]
        exact hmemId
    have hdisjPrim : holDisjoint {x | x ∈ ids} {x | x ∈ primTypeNums} := by
      rw [inDisjoint]
      rintro ⟨x, hxids, hxprim⟩
      exact fresh x hxids (by
        simp only [List.mem_cons]
        exact Or.inr (Or.inr hxprim))
    have htenvTAbbrev : tenvAbbrevOk tenvT := htenvOut.2.2
    have hnewOk : ctMapOk newMap := by
      have hok := ctMapOk_typeDefs tenvT st.nextTypeStamp defs ids
        ⟨distinct, hdisjPrim, arity.symm, valid, htenvTAbbrev⟩
      dsimp only [newMap]
      rw [dtypeAlistToFmapEqUpdateListEq]
      exact hok
    have hrangeDisj : holDisjoint
        (holFrange (composeFun (fun p : DtypeEntry => p.2.2) newMap))
        (holFrange (composeFun (fun p : DtypeEntry => p.2.2) ctMap)) := by
      have hidsType : ∀ id : TypeIdent, (fun i => i ∈ ids) id ↔ id ∈ ids :=
        fun _ => Iff.rfl
      exact dtypeRangeDisjoint hcons tenvT defs ids arity.symm hidsType
    have hokUnion : ctMapOk ctMapImpl := by
      dsimp only [ctMapImpl]
      exact ctMapOk_merge_imp newMap ctMap ⟨hrangeDisj, hnewOk, hgood.1⟩
    have hboolsImpl : ctMapHasBools ctMapImpl := by
      dsimp only [ctMapImpl]
      exact dtypeUnionHasBools hcons tenvT defs ids arity.symm hgood.2.1
    have hexnsImpl : ctMapHasExns ctMapImpl := by
      dsimp only [ctMapImpl]
      exact dtypeUnionHasExns tenvT st.nextTypeStamp defs ids arity.symm ctMap
        hgood.2.2.1
    have hlistsImpl : ctMapHasLists ctMapImpl := by
      dsimp only [ctMapImpl]
      exact dtypeUnionHasLists hcons tenvT defs ids arity.symm hgood.2.2.2
    have hgoodImpl : goodCtMap ctMapImpl :=
      ⟨hokUnion, hboolsImpl, hexnsImpl, hlistsImpl⟩
    have hconsImpl : consistentCtMap
        { st with nextTypeStamp := st.nextTypeStamp + defs.length }
        (fun _ => False) ctMapImpl := by
      refine ⟨?_, ?_⟩
      · intro id hid
        exact hid.elim
      · intro cn id
        constructor
        · intro hlook
          dsimp only [ctMapImpl] at hlook
          rw [HolFiniteMapExact.lookup_union] at hlook
          cases hnew : newMap.lookup (Stamp.typeStamp cn id) with
          | some x =>
            have hmem := dtypeNewMapMem tenvT st.nextTypeStamp defs ids hnew
            obtain ⟨cn', i, hstamp, _, hlt⟩ := mem_typeDefToCtMap tenvT
              st.nextTypeStamp defs ids (Stamp.typeStamp cn id) x hmem arity.symm
            have hi : id = i := by
              cases hstamp
              rfl
            rw [hi]
            simpa using hlt
          | none =>
            rw [hnew] at hlook
            have hi := (hcons.2 cn id).1 hlook
            have hlt : id < st.nextTypeStamp + defs.length := by omega
            simpa using hlt
        · intro hlook
          dsimp only [ctMapImpl] at hlook
          rw [HolFiniteMapExact.lookup_union] at hlook
          cases hnew : newMap.lookup (Stamp.exnStamp id) with
          | some x =>
            have hnone := dtypeNewMapExnNone tenvT st.nextTypeStamp defs ids
              arity.symm id
            dsimp only [newMap] at hnew
            rw [hnone] at hnew
            cases hnew
          | none =>
            rw [hnew] at hlook
            have hi := (hcons.2 cn id).2 hlook
            simpa using hi
    have hnodupCtors : ∀ entry ∈ defs, (entry.2.2.map Prod.fst).Nodup := by
      intro entry hentry
      obtain ⟨tvs, name, ctors⟩ := entry
      have hdup := checkCtorTenvDups tenvT defs valid (tvs, name, ctors) hentry
      have hdec : decide (ctors.map Prod.fst).Nodup = true := by
        simpa [checkDupCtors] using hdup
      simpa only [decide_eq_true_eq] using hdec
    have hBuild := buildTdefs_buildTenv tenvT defs ids st.nextTypeStamp ctMap
      ⟨hnodupCtors, arity.symm⟩
    have hBuildImpl : nsAll2 (typeCtor ctMapImpl)
        (buildTdefs st.nextTypeStamp defs) (buildCtorTenv tenvT defs ids) := by
      rw [hctEq]
      exact hBuild
    have hNewAll : typeAllEnv ctMapImpl tenvS
        { v := nsEmpty, c := buildTdefs st.nextTypeStamp defs }
        { v := nsEmpty, c := buildCtorTenv tenvT defs ids, t := newTypes } := by
      constructor
      · exact hBuildImpl
      · exact nsAll2_nsEmpty (r := fun (_ : Ident MlString MlString)
          (v : Value) (entry : Nat × SemanticT) => TypeV entry.1 ctMapImpl tenvS v entry.2)
    have hOldAll : typeAllEnv ctMapImpl tenvS env tenv :=
      typeAllEnv_weakening ctMap tenvS tenv env ctMapImpl tenvS
        ⟨hweak, weakS_refl tenvS, hall⟩
    have hAllInv : typeAllEnv ctMapImpl tenvS
        (extendDecEnv { v := nsEmpty, c := buildTdefs st.nextTypeStamp defs } env)
        (extendDecTenv
          { v := nsEmpty, c := buildCtorTenv tenvT defs ids, t := newTypes } tenv) :=
      typeAllEnv_extend ctMapImpl tenvS
        { v := nsEmpty, c := buildTdefs st.nextTypeStamp defs }
        { v := nsEmpty, c := buildCtorTenv tenvT defs ids, t := newTypes } env tenv
        ⟨hNewAll, hOldAll⟩
    have htypeSImpl : typeS ctMapImpl
        { st with nextTypeStamp := st.nextTypeStamp + defs.length }.refs tenvS :=
      typeS_weakening ctMap st.refs tenvS ctMapImpl ⟨htypeS, hweak⟩
    have hValInv : typeSoundInvariant
        { st with nextTypeStamp := st.nextTypeStamp + defs.length }
        (extendDecEnv { v := nsEmpty, c := buildTdefs st.nextTypeStamp defs } env)
        ctMapImpl tenvS (fun _ => False)
        (extendDecTenv
          { v := nsEmpty, c := buildCtorTenv tenvT defs ids, t := newTypes } tenv) :=
      ⟨htenvOut, hgoodImpl, hconsImpl, hAllInv, htypeSImpl⟩
    refine ⟨ctMapImpl, tenvS, hweak, hrange, storeTypeExtension_refl tenvS,
      hNewAll, hValInv⟩

end Flapjack.TypeSound
