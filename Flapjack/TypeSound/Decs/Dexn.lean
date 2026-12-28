module

public import Flapjack.TypeSound.Decs.Common
public import Flapjack.TypeSysProps.Constructor
public import Flapjack.NamespaceProps.Sing

@[expose] public section

/-! Source exception declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps

private abbrev CtEntry := List MlString × List SemanticT × TypeIdent

private theorem dexUpdateExnSome {next : Nat} {val : CtEntry} {stamp : Stamp}
    {x : CtEntry}
    (h : (HolFiniteMapExact.empty.updateEq (Stamp.exnStamp next, val)).lookup stamp = some x) :
    stamp = Stamp.exnStamp next ∧ x = val := by
  have hto : (HolFiniteMapExact.empty.updateEq (Stamp.exnStamp next, val)).lookup stamp =
      if stamp = Stamp.exnStamp next then some val else none := by
    rw [HolFiniteMapExact.lookup_updateEq]
    simp [FUPDATE_HOL]
  rw [hto] at h
  by_cases hk : stamp = Stamp.exnStamp next
  · subst hk
    simp only [ite_true] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [hk] at h

private theorem dexUpdateExnAt {next : Nat} {val : CtEntry} :
    (HolFiniteMapExact.empty.updateEq (Stamp.exnStamp next, val)).lookup
      (Stamp.exnStamp next) = some val := by
  simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]

private theorem dexUpdateExnNone {next : Nat} {val : CtEntry} {k : Nat}
    (hne : k ≠ next) :
    (HolFiniteMapExact.empty.updateEq (Stamp.exnStamp next, val)).lookup
      (Stamp.exnStamp k) = none := by
  simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hne]

private theorem dexUpdateTypeStampNone {next : Nat} {val : CtEntry}
    (cn : ConN) (id : Nat) :
    (HolFiniteMapExact.empty.updateEq (Stamp.exnStamp next, val)).lookup
      (Stamp.typeStamp cn id) = none := by
  simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]

private theorem texnNum_mem_primTypeNums : TexnNum ∈ primTypeNums := by
  decide

private theorem dexCtMapOk (ctMap : HolFiniteMapExact Stamp CtEntry)
    (next : Nat) (ts : List AstT) (tenvT : TenvAbbrev)
    (hok : ctMapOk ctMap) (habbrev : tenvAbbrevOk tenvT)
    (hfree : ts.all (checkFreevarsAst []) = true)
    (hnames : ts.all (checkTypeNames tenvT) = true) :
    ctMapOk ((HolFiniteMapExact.empty.updateEq
      (Stamp.exnStamp next, ([], ts.map (typeNameSubst tenvT), TexnNum))).union ctMap) := by
  obtain ⟨hok1, hok2, hok3, hok4⟩ := hok
  let newMap : HolFiniteMapExact Stamp CtEntry :=
    HolFiniteMapExact.empty.updateEq
      (Stamp.exnStamp next, ([], ts.map (typeNameSubst tenvT), TexnNum))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro stamp tvs' ts' ti hlook t ht
    rw [HolFiniteMapExact.lookup_union] at hlook
    cases hnew : newMap.lookup stamp with
    | none =>
      rw [hnew] at hlook
      exact hok1 stamp tvs' ts' ti hlook t ht
    | some x =>
      rw [hnew] at hlook
      simp only [Option.some.injEq] at hlook
      obtain ⟨_, hx⟩ := dexUpdateExnSome hnew
      have hvalTuple : ([], ts.map (typeNameSubst tenvT), TexnNum) =
          (tvs', ts', ti) := hx.symm.trans hlook
      have htvs : tvs' = [] := (congrArg Prod.fst hvalTuple).symm
      have hts : ts' = ts.map (typeNameSubst tenvT) :=
        (congrArg (fun p : CtEntry => p.2.1) hvalTuple).symm
      subst htvs
      subst hts
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact checkFreevarsTypeNameSubst [] s 0 tenvT
        ⟨habbrev, (List.all_eq_true.mp hnames) s hs,
          (List.all_eq_true.mp hfree) s hs⟩
  · intro ex tvs' ts' ti hlook
    rw [HolFiniteMapExact.lookup_union] at hlook
    cases hnew : newMap.lookup (Stamp.exnStamp ex) with
    | none =>
      rw [hnew] at hlook
      exact hok2 ex tvs' ts' ti hlook
    | some x =>
      rw [hnew] at hlook
      simp only [Option.some.injEq] at hlook
      obtain ⟨_, hx⟩ := dexUpdateExnSome hnew
      have hvalTuple : ([], ts.map (typeNameSubst tenvT), TexnNum) =
          (tvs', ts', ti) := hx.symm.trans hlook
      constructor
      · exact (congrArg Prod.fst hvalTuple).symm
      · exact (congrArg (fun p : CtEntry => p.2.2) hvalTuple).symm
  · intro cn id tvs' ts' ti hlook
    have hnone := dexUpdateTypeStampNone (next := next)
      (val := ([], ts.map (typeNameSubst tenvT), TexnNum)) cn id
    rw [HolFiniteMapExact.lookup_union, hnone] at hlook
    exact hok3 cn id tvs' ts' ti hlook
  · intro stamp1 tvs1 ts1 ti stamp2 tvs2 ts2 hpair
    obtain ⟨hlook1, hlook2⟩ := hpair
    rw [HolFiniteMapExact.lookup_union] at hlook1 hlook2
    cases hnew1 : newMap.lookup stamp1 with
    | some x1 =>
      cases hnew2 : newMap.lookup stamp2 with
      | some x2 =>
        rw [hnew1] at hlook1
        rw [hnew2] at hlook2
        obtain ⟨hstamp1, _⟩ := dexUpdateExnSome hnew1
        obtain ⟨hstamp2, _⟩ := dexUpdateExnSome hnew2
        rw [hstamp1, hstamp2]
        simp [sameType]
      | none =>
        rw [hnew1] at hlook1
        rw [hnew2] at hlook2
        simp only [Option.some.injEq] at hlook1
        obtain ⟨hstamp1, hx1⟩ := dexUpdateExnSome hnew1
        have hvalTuple : ([], ts.map (typeNameSubst tenvT), TexnNum) =
            (tvs1, ts1, ti) := hx1.symm.trans hlook1
        have hti : ti = TexnNum :=
          (congrArg (fun p : CtEntry => p.2.2) hvalTuple).symm
        cases stamp2 with
        | typeStamp cn id =>
          have htiMem : ti ∈ primTypeNums := by
            rw [hti]
            exact texnNum_mem_primTypeNums
          exact (hok3 cn id tvs2 ts2 ti hlook2 htiMem).elim
        | exnStamp ex =>
          rw [hstamp1]
          simp [sameType]
    | none =>
      cases hnew2 : newMap.lookup stamp2 with
      | some x2 =>
        rw [hnew1] at hlook1
        rw [hnew2] at hlook2
        simp only [Option.some.injEq] at hlook2
        obtain ⟨hstamp2, hx2⟩ := dexUpdateExnSome hnew2
        have hvalTuple : ([], ts.map (typeNameSubst tenvT), TexnNum) =
            (tvs2, ts2, ti) := hx2.symm.trans hlook2
        have hti : ti = TexnNum :=
          (congrArg (fun p : CtEntry => p.2.2) hvalTuple).symm
        cases stamp1 with
        | typeStamp cn id =>
          have htiMem : ti ∈ primTypeNums := by
            rw [hti]
            exact texnNum_mem_primTypeNums
          exact (hok3 cn id tvs1 ts1 ti hlook1 htiMem).elim
        | exnStamp ex =>
          rw [hstamp2]
          simp [sameType]
      | none =>
        rw [hnew1] at hlook1
        rw [hnew2] at hlook2
        exact hok4 stamp1 tvs1 ts1 ti stamp2 tvs2 ts2 ⟨hlook1, hlook2⟩

/-- An exception declaration preserves the type-soundness invariant. -/
theorem noCheck_dexn {σ : Type} (st : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (name : ConN) (ts : List AstT) :
    NoCheckSound st env [.dexn loc name ts] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dexn loc name ts) tids tenv' :=
    (typeDsSing false tenv (.dexn loc name ts) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dexn loc name ts) tids tenv' ⟨typedD, htenvOk⟩
  cases typedD with
  | exception envT nameD tsD locD free names =>
    let mappedTs := ts.map (typeNameSubst tenv.t)
    let entry : Stamp × CtEntry :=
      (Stamp.exnStamp st.nextExnStamp, ([], mappedTs, TexnNum))
    let newMap : HolFiniteMapExact Stamp CtEntry :=
      HolFiniteMapExact.empty.updateEq entry
    let ctMapImpl : HolFiniteMapExact Stamp CtEntry := newMap.union ctMap
    simp only [evaluateDecs] at hrun
    obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
    subst st'
    have hr' : r = .val
        { v := nsEmpty, c := nsSing name (ts.length, Stamp.exnStamp st.nextExnStamp) } :=
      hr.symm
    clear hrun hr
    subst r
    have hnewAt : newMap.lookup (Stamp.exnStamp st.nextExnStamp) =
        some ([], mappedTs, TexnNum) := by
      simp [newMap, entry, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
    have hnewType : ∀ (cn : ConN) (id : Nat),
        newMap.lookup (Stamp.typeStamp cn id) = none := by
      intro cn id
      simp [newMap, entry, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
    have hdisj : ∀ stamp, newMap.lookup stamp ≠ none → ctMap.lookup stamp ≠ none → False := by
      intro stamp hnew hold
      cases stamp with
      | typeStamp cn id =>
        rw [hnewType cn id] at hnew
        exact hnew rfl
      | exnStamp k =>
        by_cases hk : k = st.nextExnStamp
        · subst hk
          rw [hnewAt] at hnew
          have hlt : st.nextExnStamp < st.nextExnStamp :=
            (hcons.2 name st.nextExnStamp).2 hold
          exact absurd hlt (Nat.lt_irrefl _)
        · have hnone := dexUpdateExnNone (next := st.nextExnStamp)
            (val := ([], mappedTs, TexnNum)) hk
          change newMap.lookup (Stamp.exnStamp k) = none at hnone
          rw [hnone] at hnew
          exact hnew rfl
    have hweak : weakCT ctMapImpl ctMap :=
      disjointEnv_weakCT ctMap newMap hdisj
    have hrange : (ctMapTypeIds ctMapImpl \ ctMapTypeIds ctMap) ⊆
        ((fun _ => False : TypeIds) : Set Nat) := by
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
        obtain ⟨_, hx⟩ := dexUpdateExnSome hnew
        have hvalTuple : ([], mappedTs, TexnNum) = (tvs', ts', id) :=
          hx.symm.trans hlookImpl
        have hidTexn : id = TexnNum :=
          (congrArg (fun p : CtEntry => p.2.2) hvalTuple).symm
        have hOldRange : TexnNum ∈ ctMapTypeIds ctMap := by
          rw [memCtMapTypeIds]
          exact ⟨bindStamp, [], [], hgood.2.2.1.1⟩
        exact (hidOld (by rwa [hidTexn])).elim
    have hctorSing : nsAll2 (ModuleName := ModN) (Name := ConN)
        (Value1 := Nat × Stamp) (Value2 := CtEntry) (typeCtor ctMapImpl)
        (nsSing (ModuleName := ModN) (Name := ConN) name
          (ts.length, Stamp.exnStamp st.nextExnStamp))
        (nsSing (ModuleName := ModN) (Name := ConN) name
          ([], mappedTs, TexnNum)) := by
      rw [nsAll2_nsSing]
      constructor
      · rfl
      · refine ⟨?_, ?_⟩
        · simp [ctMapImpl, newMap, entry, HolFiniteMapExact.lookup_union,
            HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        · simp [mappedTs]
    have hNewAll : typeAllEnv ctMapImpl tenvS
        { v := nsEmpty, c := nsSing name (ts.length, Stamp.exnStamp st.nextExnStamp) }
        { v := nsEmpty, c := nsSing name ([], mappedTs, TexnNum), t := nsEmpty } := by
      constructor
      · exact hctorSing
      · exact nsAll2_nsEmpty (r := fun (_ : Ident MlString MlString)
          (v : Value) (entry : Nat × SemanticT) => TypeV entry.1 ctMapImpl tenvS v entry.2)
    have hOldAll : typeAllEnv ctMapImpl tenvS env tenv :=
      typeAllEnv_weakening ctMap tenvS tenv env ctMapImpl tenvS
        ⟨hweak, weakS_refl tenvS, hall⟩
    have hokImpl : ctMapOk ctMapImpl := by
      have h := dexCtMapOk ctMap st.nextExnStamp ts tenv.t hgood.1 htenvOk.2.2
        free names
      simpa [ctMapImpl, newMap, entry, mappedTs] using h
    have hboolsImpl : ctMapHasBools ctMapImpl := by
      obtain ⟨hb1, hb2, hb3⟩ := hgood.2.1
      refine ⟨?_, ?_, ?_⟩
      · have hnone := hnewType (ofString "True") boolTypeNum
        simp [ctMapImpl, HolFiniteMapExact.lookup_union, hnone, hb1]
      · have hnone := hnewType (ofString "False") boolTypeNum
        simp [ctMapImpl, HolFiniteMapExact.lookup_union, hnone, hb2]
      · intro cn hne
        have hnone := hnewType cn boolTypeNum
        simp [ctMapImpl, HolFiniteMapExact.lookup_union, hnone, hb3 cn hne]
    have hexnsImpl : ctMapHasExns ctMapImpl := by
      obtain ⟨he1, he2, he3, he4⟩ := hgood.2.2.1
      have lookNone : ∀ (s : Stamp) (v : CtEntry), ctMap.lookup s = some v →
          newMap.lookup s = none := by
        intro s v hv
        cases s with
        | typeStamp cn id => exact hnewType cn id
        | exnStamp k =>
          have hold : ctMap.lookup (Stamp.exnStamp k) ≠ none := by
            rw [hv]
            simp
          have hlt : k < st.nextExnStamp := (hcons.2 name k).2 hold
          exact dexUpdateExnNone (next := st.nextExnStamp)
            (val := ([], mappedTs, TexnNum)) (Nat.ne_of_lt hlt)
      have hbind : newMap.lookup bindStamp = none := lookNone bindStamp ([], [], TexnNum) he1
      have hchr : newMap.lookup chrStamp = none := lookNone chrStamp ([], [], TexnNum) he2
      have hdiv : newMap.lookup divStamp = none := lookNone divStamp ([], [], TexnNum) he3
      have hsub : newMap.lookup subscriptStamp = none :=
        lookNone subscriptStamp ([], [], TexnNum) he4
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [ctMapImpl, HolFiniteMapExact.lookup_union, hbind, he1]
      · simp [ctMapImpl, HolFiniteMapExact.lookup_union, hchr, he2]
      · simp [ctMapImpl, HolFiniteMapExact.lookup_union, hdiv, he3]
      · simp [ctMapImpl, HolFiniteMapExact.lookup_union, hsub, he4]
    have hlistsImpl : ctMapHasLists ctMapImpl := by
      obtain ⟨hl1, hl2, hl3⟩ := hgood.2.2.2
      refine ⟨?_, ?_, ?_⟩
      · have hnone := hnewType (ofString "[]") listTypeNum
        simp [ctMapImpl, HolFiniteMapExact.lookup_union, hnone, hl1]
      · have hnone := hnewType (ofString "::") listTypeNum
        simp [ctMapImpl, HolFiniteMapExact.lookup_union, hnone, hl2]
      · intro cn hne
        have hnone := hnewType cn listTypeNum
        simp [ctMapImpl, HolFiniteMapExact.lookup_union, hnone, hl3 cn hne]
    have hgoodImpl : goodCtMap ctMapImpl :=
      ⟨hokImpl, hboolsImpl, hexnsImpl, hlistsImpl⟩
    have hconsImpl : consistentCtMap
        { st with nextExnStamp := st.nextExnStamp + 1 }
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
            rw [hnewType cn id] at hnew
            cases hnew
          | none =>
            rw [hnew] at hlook
            have hi := (hcons.2 cn id).1 hlook
            exact hi
        · intro hlook
          dsimp only [ctMapImpl] at hlook
          rw [HolFiniteMapExact.lookup_union] at hlook
          cases hnew : newMap.lookup (Stamp.exnStamp id) with
          | none =>
            rw [hnew] at hlook
            have hi := (hcons.2 cn id).2 hlook
            change id < st.nextExnStamp + 1
            omega
          | some x =>
            obtain ⟨hstamp, _⟩ := dexUpdateExnSome hnew
            have hidNext : id = st.nextExnStamp := by injection hstamp
            change id < st.nextExnStamp + 1
            omega
    have htypeSImpl : typeS ctMapImpl
        { st with nextExnStamp := st.nextExnStamp + 1 }.refs tenvS :=
      typeS_weakening ctMap st.refs tenvS ctMapImpl ⟨htypeS, hweak⟩
    have hAllInv : typeAllEnv ctMapImpl tenvS
        (extendDecEnv
          { v := nsEmpty, c := nsSing name (ts.length, Stamp.exnStamp st.nextExnStamp) } env)
        (extendDecTenv
          ⟨nsEmpty, nsSing name ([], mappedTs, TexnNum), nsEmpty⟩ tenv) :=
      typeAllEnv_extend ctMapImpl tenvS
        { v := nsEmpty, c := nsSing name (ts.length, Stamp.exnStamp st.nextExnStamp) }
        ⟨nsEmpty, nsSing name ([], mappedTs, TexnNum), nsEmpty⟩ env tenv
        ⟨hNewAll, hOldAll⟩
    have hValInv : typeSoundInvariant
        { st with nextExnStamp := st.nextExnStamp + 1 }
        (extendDecEnv
          { v := nsEmpty, c := nsSing name (ts.length, Stamp.exnStamp st.nextExnStamp) } env)
        ctMapImpl tenvS (fun _ => False)
        (extendDecTenv ⟨nsEmpty, nsSing name ([], mappedTs, TexnNum), nsEmpty⟩ tenv) :=
      ⟨htenvOut, hgoodImpl, hconsImpl, hAllInv, htypeSImpl⟩
    refine ⟨ctMapImpl, tenvS, hweak, hrange, storeTypeExtension_refl tenvS,
      hNewAll, hValInv⟩

end Flapjack.TypeSound
