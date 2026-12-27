module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Simple source-expression type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- The empty expression list preserves source typing. -/
theorem expSound_nil {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) : ExpSound ctMap s env [] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, _, htyped⟩ := hprem
  cases htyped
  simp only [evaluate] at hrun
  simp only [Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
  exact List.Forall₂.nil

/-- A literal expression preserves source typing. -/
theorem expSound_lit {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (lit : Lit) :
    ExpSound ctMap s env [.lit lit] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, _, htyped⟩ := hprem
  simp only [evaluate] at hrun
  simp only [Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head with
    | intLit _ n =>
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons (TypeV.intLit tvs ctMap tenvS n) List.Forall₂.nil
    | charLit _ c =>
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons (TypeV.charLit tvs ctMap tenvS c) List.Forall₂.nil
    | stringLit _ s =>
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons (TypeV.stringLit tvs ctMap tenvS s) List.Forall₂.nil
    | word8Lit _ w =>
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons (TypeV.word8Lit tvs ctMap tenvS w) List.Forall₂.nil
    | word64Lit _ w =>
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons (TypeV.word64Lit tvs ctMap tenvS w) List.Forall₂.nil
    | float64Lit _ w =>
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons (TypeV.float64Lit tvs ctMap tenvS w) List.Forall₂.nil

/-- A function expression preserves source typing. -/
theorem expSound_fn {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (name : VarN) (body : AstHOL.Exp) :
    ExpSound ctMap s env [.fn name body] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, _, htyped⟩ := hprem
  simp only [evaluate] at hrun
  simp only [Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head with
    | fn _ _ _ t1 t2 free typed =>
      have hnumBind : numTvs (bindTvar tvs tenvE) = tvs :=
        expNumTvs_bindTvar tvs tenvE hnum
      have hfree : checkFreevars tvs [] t1 = true := by
        simpa [hnumBind] using free
      have hvalues : TypeVEnv ctMap tenvS env.v (addTenvE tenvE tenv.v) := by
        have hcall := hall
        simp only [typeAllEnv] at hcall
        exact (typeVEnv_iff ctMap tenvS env.v (addTenvE tenvE tenv.v)).mpr hcall.2
      have hclosure : TypeV tvs ctMap tenvS (.closure env name body) (Tfn t1 t2) :=
        TypeV.closure tvs ctMap tenvS env tenv tenvE name body t1 t2
          htenvOk hEok hnum hall.1 hvalues hfree typed
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons hclosure List.Forall₂.nil

/-- A variable expression preserves source typing. -/
theorem expSound_var {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (name : Ident ModN VarN) :
    ExpSound ctMap s env [.var name] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, _, htyped⟩ := hprem
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head with
    | var _ _ t args arityTvs arity free lookup =>
      have hnumBind : numTvs (bindTvar tvs tenvE) = tvs :=
        expNumTvs_bindTvar tvs tenvE hnum
      have hfree : args.all (checkFreevars tvs []) = true := by
        simpa [hnumBind] using free
      have hlookup : lookupVar name (bindTvar tvs tenvE) tenv =
          some (args.length, t) := by
        simpa [arity] using lookup
      obtain ⟨v, hvlook, hvtyped⟩ :=
        lookupVar_sound name tvs tenvE args t ctMap tenvS env tenv
          ⟨hlookup, hok.1, hEok, hnum, hfree, hall⟩
      simp only [evaluate, hvlook] at hrun
      simp only [Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, ?_⟩
      exact List.Forall₂.cons hvtyped List.Forall₂.nil

/-- A type-annotated expression preserves source typing. -/
theorem expSound_tannot {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp) (typ : AstT)
    (ih : ExpSound ctMap s env [expr]) :
    ExpSound ctMap s env [.tannot expr typ] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head with
    | annotation _ _ _ free names typed =>
      have hval' : tvs ≠ 0 → ([expr] : List AstHOL.Exp).all isValue = true := by
        intro hne
        have hallv := hval hne
        simpa [isValue] using hallv
      have htyped' : TypeEs tenv (bindTvar tvs tenvE) [expr]
          [typeNameSubst tenv.t typ] :=
        TypeEs.cons tenv (bindTvar tvs tenvE) expr [] (typeNameSubst tenv.t typ) []
          typed (TypeEs.nil tenv (bindTvar tvs tenvE))
      exact ih r s' tenv tenvE [typeNameSubst tenv.t typ] tvs tenvS
        ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval', htyped'⟩

/-- A location-annotated expression preserves source typing. -/
theorem expSound_lannot {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (loc : Flapjack.Misc.Location.Locs)
    (ih : ExpSound ctMap s env [expr]) :
    ExpSound ctMap s env [.lannot expr loc] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head with
    | location _ _ _ _ typed =>
      have hval' : tvs ≠ 0 → ([expr] : List AstHOL.Exp).all isValue = true := by
        intro hne
        have hallv := hval hne
        simpa [isValue] using hallv
      have htyped' : TypeEs tenv (bindTvar tvs tenvE) [expr] [tHead] :=
        TypeEs.cons tenv (bindTvar tvs tenvE) expr [] tHead [] typed
          (TypeEs.nil tenv (bindTvar tvs tenvE))
      exact ih r s' tenv tenvE [tHead] tvs tenvS
        ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval', htyped'⟩

end Flapjack.TypeSound
