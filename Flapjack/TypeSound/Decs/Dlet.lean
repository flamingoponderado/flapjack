module

public import Flapjack.TypeSound.Decs.Common

@[expose] public section

/-! Source `let` declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- A source `let` declaration preserves the type-soundness invariant. -/
theorem noCheck_dlet {σ : Type} (st : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (pat : Pat) (expr : AstHOL.Exp) :
    NoCheckSound st env [.dlet loc pat expr] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dlet loc pat expr) tids tenv' :=
    (typeDsSing false tenv (.dlet loc pat expr) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dlet loc pat expr) tids tenv' ⟨typedD, htenvOk⟩
  cases typedD with
  | value tvs _ _ _ t bindings _ hval hdistinct hpat hexpr _ =>
    have hEmptyOk : tenvValExpOk TenvValExp.empty := trivial
    have hEmptyZero : numTvs TenvValExp.empty = 0 := rfl
    have hHallEmpty : typeAllEnv ctMap tenvS env
        { tenv with v := addTenvE TenvValExp.empty tenv.v } := by
      simpa [addTenvE] using hall
    have hevery : everyExp (oneConCheck env.c) expr = true :=
      (typeE_conCheck ctMap env.c).1 tenv (bindTvar tvs TenvValExp.empty) expr t
        hexpr hall.1
    have hcond : ((patBindings pat).Nodup &&
        everyExp (oneConCheck env.c) expr) = true := by
      simp [hdistinct, hevery]
    have hValPrem : tvs ≠ 0 → ([expr] : List AstHOL.Exp).all isValue = true := by
      intro _
      simpa using hval
    have hEs : TypeEs tenv (bindTvar tvs TenvValExp.empty) [expr] [t] :=
      TypeEs.cons tenv (bindTvar tvs TenvValExp.empty) expr [] t [] hexpr
        (TypeEs.nil tenv (bindTvar tvs TenvValExp.empty))
    simp only [evaluateDecs, hcond, ite_true] at hrun
    cases hExprRun : evaluate st env [expr] with
    | mk st1 exprResult =>
      rw [hExprRun] at hrun
      dsimp only at hrun
      obtain ⟨tenvSImpl, htypeSImpl, hextImpl, hsType1, hsExn1, hmatchExpr⟩ :=
        (exp_type_sound ctMap).1 st env [expr] exprResult st1 tenv
          TenvValExp.empty [t] tvs tenvS
          ⟨hExprRun, htenvOk, hEmptyOk, hgood, hEmptyZero, hHallEmpty,
            htypeS, hValPrem, hEs⟩
      have hconsStamps : consistentCtMap st1 (fun _ => False) ctMap :=
        consistentCtMap_stamps hsType1 hsExn1 hcons
      have hallImpl : typeAllEnv ctMap tenvSImpl env tenv :=
        typeAllEnv_weaken_ext (weakCT_refl ctMap) hextImpl hall
      have hErrInv : typeSoundInvariant st1 env ctMap tenvSImpl (fun _ => False) tenv :=
        ⟨htenvOk, hgood, hconsStamps, hallImpl, htypeSImpl⟩
      cases exprResult with
      | err err =>
        dsimp only at hrun
        cases err with
        | raise v =>
          have hv : TypeV 0 ctMap tenvSImpl v Texn := hmatchExpr
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
          have hst' : st' = st1 := hst.symm
          have hr' : r = .err (.raise v) := hr.symm
          subst st'
          subst r
          exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
            ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, hv, hErrInv⟩
        | abort a =>
          cases a with
          | typeError =>
            have hfalse : False := hmatchExpr
            exact hfalse.elim
          | timeoutError =>
            obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
            have hst' : st' = st1 := hst.symm
            have hr' : r = .err (.abort .timeoutError) := hr.symm
            subst st'
            subst r
            exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
              ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, trivial⟩
          | ffiError event =>
            obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
            have hst' : st' = st1 := hst.symm
            have hr' : r = .err (.abort (.ffiError event)) := hr.symm
            subst st'
            subst r
            exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
              ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, trivial⟩
      | val values =>
        dsimp only at hrun
        obtain ⟨v, hvalues, hvVal⟩ := forall₂_singleton hmatchExpr
        have hhead : headValue values = v := by
          rw [hvalues]
          rfl
        have hvHead : TypeV tvs ctMap tenvSImpl (headValue values) t := by
          simpa [hhead] using hvVal
        have hpatSound := pat_type_sound.1 env.c st1.refs pat (headValue values)
          [] tenv ctMap [] t bindings tenvSImpl tvs
          ⟨hgood.1, hall.1, hvHead, hpat, htypeSImpl, List.Forall₂.nil⟩
        rcases hpatSound with hno | ⟨bindings', hmatch, hrelBind⟩
        · have hrunErr : (st1, .err (.raise bindExnV)) = (st', r) := by
            simpa [hno] using hrun
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrunErr
          have hst' : st' = st1 := hst.symm
          have hr' : r = .err (.raise bindExnV) := hr.symm
          subst st'
          subst r
          obtain ⟨-, -, hbindExn, -⟩ := typeV_exn 0 ctMap tenvSImpl hgood.2.2.1
          have hvExn : TypeV 0 ctMap tenvSImpl bindExnV Texn := by
            simpa [bindExnV] using hbindExn
          exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
            ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, hvExn, hErrInv⟩
        · have hrunVal : (st1, .val { v := alistToNs bindings', c := nsEmpty }) =
              (st', r) := by
            simpa [hmatch] using hrun
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrunVal
          have hst' : st' = st1 := hst.symm
          have hr' : r = .val { v := alistToNs bindings', c := nsEmpty } := hr.symm
          subst st'
          subst r
          have hrel' : List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
              p.1 = q.1 ∧ TypeV tvs ctMap tenvSImpl p.2 q.2)
              bindings' bindings := by
            simpa using hrelBind
          have hmapRel := forall₂_tenvAddTvs hrel'
          have hNewAll : typeAllEnv ctMap tenvSImpl
              { v := alistToNs bindings', c := nsEmpty }
              ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ := by
            refine ⟨?_, ?_⟩
            · simpa [alistToNs] using
                (nsAll2_nsEmpty (r := typeCtor ctMap)
                  (M := ModN) (N := ConN)
                  (V := Nat × Stamp) (W := List MlString × List SemanticT × TypeIdent))
            · apply nsAll2_alistToNs
              simpa [tenvAddTvs] using hmapRel
          have hallVal : typeAllEnv ctMap tenvSImpl
              (extendDecEnv { v := alistToNs bindings', c := nsEmpty } env)
              (extendDecTenv ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ tenv) :=
            typeAllEnv_extend ctMap tenvSImpl
              { v := alistToNs bindings', c := nsEmpty }
              ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩
              env tenv ⟨hNewAll, hallImpl⟩
          have hValInv : typeSoundInvariant st1
              (extendDecEnv { v := alistToNs bindings', c := nsEmpty } env)
              ctMap tenvSImpl (fun _ => False)
              (extendDecTenv ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ tenv) :=
            ⟨htenvOut, hgood, hconsStamps, hallVal, htypeSImpl⟩
          exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
            ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, hNewAll, hValInv⟩
  | monomorphic _ _ _ t bindings _ _ hdistinct hpat hexpr =>
    have hEmptyOk : tenvValExpOk TenvValExp.empty := trivial
    have hEmptyZero : numTvs TenvValExp.empty = 0 := rfl
    have hHallEmpty : typeAllEnv ctMap tenvS env
        { tenv with v := addTenvE TenvValExp.empty tenv.v } := by
      simpa [addTenvE] using hall
    have hevery : everyExp (oneConCheck env.c) expr = true :=
      (typeE_conCheck ctMap env.c).1 tenv TenvValExp.empty expr t hexpr hall.1
    have hcond : ((patBindings pat).Nodup &&
        everyExp (oneConCheck env.c) expr) = true := by
      simp [hdistinct, hevery]
    have hValPrem : (0 : Nat) ≠ 0 → ([expr] : List AstHOL.Exp).all isValue = true :=
      fun hne => absurd rfl hne
    have hEs : TypeEs tenv (bindTvar 0 TenvValExp.empty) [expr] [t] := by
      refine TypeEs.cons tenv (bindTvar 0 TenvValExp.empty) expr [] t [] ?_
        (TypeEs.nil tenv (bindTvar 0 TenvValExp.empty))
      simpa [bindTvar_zero] using hexpr
    simp only [evaluateDecs, hcond, ite_true] at hrun
    cases hExprRun : evaluate st env [expr] with
    | mk st1 exprResult =>
      rw [hExprRun] at hrun
      dsimp only at hrun
      obtain ⟨tenvSImpl, htypeSImpl, hextImpl, hsType1, hsExn1, hmatchExpr⟩ :=
        (exp_type_sound ctMap).1 st env [expr] exprResult st1 tenv
          TenvValExp.empty [t] 0 tenvS
          ⟨hExprRun, htenvOk, hEmptyOk, hgood, hEmptyZero, hHallEmpty,
            htypeS, hValPrem, hEs⟩
      have hconsStamps : consistentCtMap st1 (fun _ => False) ctMap :=
        consistentCtMap_stamps hsType1 hsExn1 hcons
      have hallImpl : typeAllEnv ctMap tenvSImpl env tenv :=
        typeAllEnv_weaken_ext (weakCT_refl ctMap) hextImpl hall
      have hErrInv : typeSoundInvariant st1 env ctMap tenvSImpl (fun _ => False) tenv :=
        ⟨htenvOk, hgood, hconsStamps, hallImpl, htypeSImpl⟩
      cases exprResult with
      | err err =>
        dsimp only at hrun
        cases err with
        | raise v =>
          have hv : TypeV 0 ctMap tenvSImpl v Texn := hmatchExpr
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
          have hst' : st' = st1 := hst.symm
          have hr' : r = .err (.raise v) := hr.symm
          subst st'
          subst r
          exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
            ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, hv, hErrInv⟩
        | abort a =>
          cases a with
          | typeError =>
            have hfalse : False := hmatchExpr
            exact hfalse.elim
          | timeoutError =>
            obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
            have hst' : st' = st1 := hst.symm
            have hr' : r = .err (.abort .timeoutError) := hr.symm
            subst st'
            subst r
            exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
              ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, trivial⟩
          | ffiError event =>
            obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
            have hst' : st' = st1 := hst.symm
            have hr' : r = .err (.abort (.ffiError event)) := hr.symm
            subst st'
            subst r
            exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
              ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, trivial⟩
      | val values =>
        dsimp only at hrun
        obtain ⟨v, hvalues, hvVal⟩ := forall₂_singleton hmatchExpr
        have hhead : headValue values = v := by
          rw [hvalues]
          rfl
        have hvHead : TypeV 0 ctMap tenvSImpl (headValue values) t := by
          simpa [hhead] using hvVal
        have hpatSound := pat_type_sound.1 env.c st1.refs pat (headValue values)
          [] tenv ctMap [] t bindings tenvSImpl 0
          ⟨hgood.1, hall.1, hvHead, hpat, htypeSImpl, List.Forall₂.nil⟩
        rcases hpatSound with hno | ⟨bindings', hmatch, hrelBind⟩
        · have hrunErr : (st1, .err (.raise bindExnV)) = (st', r) := by
            simpa [hno] using hrun
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrunErr
          have hst' : st' = st1 := hst.symm
          have hr' : r = .err (.raise bindExnV) := hr.symm
          subst st'
          subst r
          obtain ⟨-, -, hbindExn, -⟩ := typeV_exn 0 ctMap tenvSImpl hgood.2.2.1
          have hvExn : TypeV 0 ctMap tenvSImpl bindExnV Texn := by
            simpa [bindExnV] using hbindExn
          exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
            ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, hvExn, hErrInv⟩
        · have hrunVal : (st1, .val { v := alistToNs bindings', c := nsEmpty }) =
              (st', r) := by
            simpa [hmatch] using hrun
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrunVal
          have hst' : st' = st1 := hst.symm
          have hr' : r = .val { v := alistToNs bindings', c := nsEmpty } := hr.symm
          subst st'
          subst r
          have hrel' : List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
              p.1 = q.1 ∧ TypeV 0 ctMap tenvSImpl p.2 q.2)
              bindings' bindings := by
            simpa using hrelBind
          have hmapRel := forall₂_tenvAddTvs hrel'
          have hNewAll : typeAllEnv ctMap tenvSImpl
              { v := alistToNs bindings', c := nsEmpty }
              ⟨alistToNs (tenvAddTvs 0 bindings), nsEmpty, nsEmpty⟩ := by
            refine ⟨?_, ?_⟩
            · simpa [alistToNs] using
                (nsAll2_nsEmpty (r := typeCtor ctMap)
                  (M := ModN) (N := ConN)
                  (V := Nat × Stamp) (W := List MlString × List SemanticT × TypeIdent))
            · apply nsAll2_alistToNs
              simpa [tenvAddTvs] using hmapRel
          have hallVal : typeAllEnv ctMap tenvSImpl
              (extendDecEnv { v := alistToNs bindings', c := nsEmpty } env)
              (extendDecTenv ⟨alistToNs (tenvAddTvs 0 bindings), nsEmpty, nsEmpty⟩ tenv) :=
            typeAllEnv_extend ctMap tenvSImpl
              { v := alistToNs bindings', c := nsEmpty }
              ⟨alistToNs (tenvAddTvs 0 bindings), nsEmpty, nsEmpty⟩
              env tenv ⟨hNewAll, hallImpl⟩
          have hValInv : typeSoundInvariant st1
              (extendDecEnv { v := alistToNs bindings', c := nsEmpty } env)
              ctMap tenvSImpl (fun _ => False)
              (extendDecTenv ⟨alistToNs (tenvAddTvs 0 bindings), nsEmpty, nsEmpty⟩ tenv) :=
            ⟨htenvOut, hgood, hconsStamps, hallVal, htypeSImpl⟩
          exact ⟨ctMap, tenvSImpl, weakCT_refl ctMap,
            ctMapTypeIds_diff_self ctMap (fun _ => False), hextImpl, hNewAll, hValInv⟩

end Flapjack.TypeSound
