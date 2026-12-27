module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Source pattern-match-row type-soundness cases and row premises. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- A source branch list is the HOL `type_pes` premises at variable count zero. -/
theorem typePes_of_typeBranches (tenv : TypeEnv) (localEnv : TenvValExp)
    (t1 t2 : SemanticT) (pes : List (Pat × AstHOL.Exp))
    (hnum : numTvs localEnv = 0)
    (branches : TypeBranches tenv localEnv t1 t2 pes) :
    typePes 0 0 tenv localEnv pes t1 t2 := by
  unfold typePes
  intro p e hmem
  obtain ⟨bindings, hnodup, hpat, hexpr⟩ :=
    (typeBranches_iff tenv localEnv t1 t2 pes).mp branches p e hmem
  refine ⟨bindings, hnodup, ?_, ?_⟩
  · simpa [hnum] using hpat
  · simpa using hexpr

/-- Every typed pattern row makes the source match-possibility check succeed. -/
theorem canPmatchAll_of_typePes {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (tenv : TypeEnv) (tenvE : TenvValExp)
    (pes : List (Pat × AstHOL.Exp)) (value : Value) (t1 t2 : SemanticT)
    (tvs : Nat) (tenvS : HolFiniteMapExact Nat StoreT)
    (h : ctMapOk ctMap ∧ nsAll2 (typeCtor ctMap) env.c tenv.c ∧
      typeS ctMap s.refs tenvS ∧ typePes tvs tvs tenv tenvE pes t1 t2 ∧
      TypeV tvs ctMap tenvS value t1) :
    canPmatchAll env.c s.refs (pes.map Prod.fst) value = true := by
  obtain ⟨hok, hcenv, htypeS, hpes, hvalue⟩ := h
  unfold canPmatchAll
  rw [List.all_eq_true]
  intro pattern hmem
  obtain ⟨entry, hentry, hfst⟩ := List.mem_map.mp hmem
  obtain ⟨p, e⟩ := entry
  subst hfst
  obtain ⟨bindings, hnodup, hpat, hexpr⟩ := hpes p e hentry
  have hpm := pat_type_sound.1 env.c s.refs p value [] tenv ctMap [] t1
    bindings tenvS tvs ⟨hok, hcenv, hvalue, hpat, htypeS, List.Forall₂.nil⟩
  rcases hpm with hno | ⟨bindings', hmatch, _⟩
  · simp [hno]
  · simp [hmatch]

/-- An empty pattern-match row list propagates the typed exception value. -/
theorem matchSound_nil {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (value errValue : Value) :
    MatchSound ctMap s env value [] errValue := by
  intro r s' tenv tenvE t1 t2 tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hValue, hErr, _⟩ := hprem
  simp only [evaluateMatch, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨tenvS, htypeS, storeTypeExtension_refl tenvS, rfl, rfl, hErr⟩

private theorem forall₂_add_tvs {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT}
    {l1 : List (VarN × Value)} {l2 : List (VarN × SemanticT)}
    (h : List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
        p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) l1 l2) :
    List.Forall₂ (fun (p : VarN × Value) (q : VarN × Nat × SemanticT) =>
        p.1 = q.1 ∧ TypeV q.2.1 ctMap tenvS p.2 q.2.2)
      l1 (l2.map fun (x, t) => (x, (tvs, t))) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hhead htail ih =>
    rw [List.map_cons]
    refine List.Forall₂.cons ⟨hhead.1, ?_⟩ ih
    simpa using hhead.2

/-- A pattern-match row list preserves source typing row by row. -/
theorem matchSound_cons {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (value : Value) (pat : Pat)
    (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp)) (errValue : Value)
    (ihBody : ∀ (bindings : List (VarN × Value)),
      (patBindings pat).Nodup ∧ pmatch env.c s.refs pat value [] = .match bindings →
        ExpSound ctMap s { env with v := nsAppend (alistToNs bindings) env.v } [expr])
    (ihTail : (patBindings pat).Nodup ∧
      pmatch env.c s.refs pat value [] = .noMatch →
        MatchSound ctMap s env value rows errValue) :
    MatchSound ctMap s env value ((pat, expr) :: rows) errValue := by
  intro r s' tenv tenvE t1 t2 tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hValue, hErr, hpes⟩ := hprem
  obtain ⟨hnodup, ⟨bindingsTyped, hpatTyped, hexprTyped⟩, htailPes⟩ :=
    (typePes_cons tvs tvs tenv tenvE pat expr rows t1 t2).mp hpes
  have hpatSound := pat_type_sound.1 env.c s.refs pat value [] tenv ctMap [] t1
    bindingsTyped tenvS tvs ⟨hok.1, hall.1, hValue, hpatTyped, htypeS, List.Forall₂.nil⟩
  rcases hpatSound with hno | ⟨bindings', hmatch, hrel⟩
  · have hrunTail : evaluateMatch s env value rows errValue = (s', r) := by
      simpa [evaluateMatch, hnodup, hno] using hrun
    exact ihTail ⟨hnodup, hno⟩ r s' tenv tenvE t1 t2 tvs tenvS
      ⟨hrunTail, htenvOk, hEok, hok, hnum, hall, htypeS, hValue, hErr, htailPes⟩
  · let env' : SemEnv Value :=
      { env with v := nsAppend (alistToNs bindings') env.v }
    let tenvE' : TenvValExp := bindVarList tvs bindingsTyped tenvE
    have hrunBody : evaluate s env' [expr] = (s', r) := by
      simpa [evaluateMatch, hnodup, hmatch, env'] using hrun
    have hEok' : tenvValExpOk tenvE' :=
      typeP_bvl.1 tvs tenv pat t1 bindingsTyped hpatTyped tenvE hEok
    have hnum' : numTvs tenvE' = 0 := by
      rw [numTvsBindVarList]
      exact hnum
    have hrel' : List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
        p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings' bindingsTyped := by
      simpa using hrel
    have hmapRel : List.Forall₂ (fun (p : VarN × Value) (q : VarN × Nat × SemanticT) =>
        p.1 = q.1 ∧ TypeV q.2.1 ctMap tenvS p.2 q.2.2)
        bindings' (bindingsTyped.map fun (x, t) => (x, (tvs, t))) :=
      forall₂_add_tvs hrel'
    have hrecEnv : env'.v = nsBindList bindings' env.v := by
      simp [env', nsAppend_to_nsBindList]
    have htenvAdd : addTenvE tenvE' tenv.v =
        nsBindList (bindingsTyped.map fun (x, t) => (x, (tvs, t)))
          (addTenvE tenvE tenv.v) :=
      addTenvE_bvl tvs bindingsTyped tenvE tenv.v
    have hall' : typeAllEnv ctMap tenvS env'
        { tenv with v := addTenvE tenvE' tenv.v } := by
      refine ⟨hall.1, ?_⟩
      change nsAll2 (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2)
        (nsAppend (alistToNs bindings') env.v) (addTenvE tenvE' tenv.v)
      rw [nsAppend_to_nsBindList, htenvAdd]
      exact nsAll2_nsBindList (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2)
        bindings' (bindingsTyped.map fun (x, t) => (x, (tvs, t)))
        env.v (addTenvE tenvE tenv.v) ⟨hmapRel, hall.2⟩
    have hBodyTypes : TypeEs tenv (bindTvar 0 tenvE') [expr] [t2] := by
      refine TypeEs.cons tenv (bindTvar 0 tenvE') expr [] t2 [] ?_
        (TypeEs.nil tenv (bindTvar 0 tenvE'))
      simpa [tenvE', bindTvar_zero] using hexprTyped
    obtain ⟨tenvSImpl, htypeSImpl, hext, hsType, hsExn, hmatchBody⟩ :=
      (ihBody bindings' ⟨hnodup, hmatch⟩) r s' tenv tenvE' [t2] 0 tenvS
        ⟨hrunBody, htenvOk, hEok', hok, hnum', hall', htypeS,
          fun hne => absurd rfl hne, hBodyTypes⟩
    refine ⟨tenvSImpl, htypeSImpl, hext, hsType, hsExn, ?_⟩
    cases r with
    | val vs =>
      obtain ⟨v, hvs, hv⟩ := forall₂_singleton hmatchBody
      rw [hvs]
      simp only [headValue_cons]
      exact typeV_weakening 0 ctMap tenvSImpl v t2 hv tvs ctMap tenvSImpl
        ⟨Or.inl rfl, weakCT_refl ctMap, weakS_refl tenvSImpl⟩
    | err err =>
      cases err with
      | raise v => exact hmatchBody
      | abort a =>
        cases a with
        | typeError => exact hmatchBody.elim
        | timeoutError => exact trivial
        | ffiError _ => exact trivial

end Flapjack.TypeSound
