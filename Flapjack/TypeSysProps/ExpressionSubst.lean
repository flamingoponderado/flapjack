module

public import Flapjack.TypeSysProps.PatternSubst
public import Flapjack.TypeSysProps.Expression
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSysProps.DbSubst

@[expose] public section

/-!
# Expression typing under de Bruijn substitution

Counterpart of `cakeml/semantics/proofs/typeSysPropsScript.sml`'s
`type_e_subst` and its local specialization `type_e_subst_lem`.
-/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.AstHOL Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSoundInvariants

/-- Flapjack abbreviation for the substituted local environment in
`type_e_subst`: substituting the outer component and binding the type
variables of the closed inner component. It has no separate HOL declaration. -/
private abbrev substLocalEnv (tenvE2 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
    (tenvE1 : TenvValExp) : TenvValExp :=
  dbMerge (deBruijnSubstTenvE targs tenvE1) (bindTvar tvs tenvE2)


private theorem numTvs_envEq (tenvE1 : TenvValExp) (targs : List SemanticT)
    (tenvE2 : TenvValExp) (hnum : numTvs tenvE2 = 0) :
    numTvs (dbMerge tenvE1 (bindTvar targs.length tenvE2)) =
      numTvs tenvE1 + targs.length := by
  rw [numTvs_dbMerge, bindTvar_rewrites.2.1]
  omega

private theorem numTvs_substLocalEnv (tenvE2 : TenvValExp) (targs : List SemanticT)
    (tvs : Nat) (tenvE1 : TenvValExp) (hnum : numTvs tenvE2 = 0) :
    numTvs (substLocalEnv tenvE2 targs tvs tenvE1) = numTvs tenvE1 + tvs := by
  simp only [substLocalEnv, numTvs_dbMerge, numTvs_deBruijnSubstTenvE,
    bindTvar_rewrites.2.1]
  omega


private theorem typeSubstMap_deBruijnSubst_list (types : List SemanticT)
    (params : List MlString) (args targs' : List SemanticT) (inc : Nat)
    (hlen : params.length = args.length)
    (hfree : types.all (checkFreevars 0 params) = true) :
    (types.map (typeSubst (typeSubstMap (params.zip args)))).map
        (deBruijnSubst inc targs') =
      types.map (typeSubst (typeSubstMap
        (params.zip (args.map (deBruijnSubst inc targs'))))) := by
  have hmap := typeSubst_deBruijnSubst_list (α := Unit) (β := Unit) () params ()
    args targs' types inc ⟨hlen, hfree⟩
  simpa [alistToFmap_eq_typeSubstMap] using hmap

private theorem nsLookup_classical {V : Type}
    (env : Namespace MlString MlString V) (id : Ident MlString MlString) (v : V)
    (h : @nsLookup _ _ _ instDecidableEqMlString instDecidableEqMlString env id =
      some v) :
    @nsLookup _ _ _ (Classical.typeDecidableEq MlString)
      (Classical.typeDecidableEq MlString) env id = some v := by
  have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
    instDecidableEqMlString (Classical.typeDecidableEq MlString)
    instDecidableEqMlString (Classical.typeDecidableEq MlString) env id
  rw [← irrel]
  exact h

private theorem bindVarList_dbMerge (tvs : Nat)
    (bindings : List (MlString × SemanticT)) (e1 e2 : TenvValExp) :
    bindVarList tvs bindings (dbMerge e1 e2) =
      dbMerge (bindVarList tvs bindings e1) e2 := by
  induction bindings generalizing e1 with
  | nil => simp [bindVarList]
  | cons entry rest ih =>
    rcases entry with ⟨name, ty⟩
    simp only [bindVarList, dbMerge, ih]

private theorem lookup_map_snd_none {α β γ : Type} [BEq α] [LawfulBEq α]
    (name : α) (bindings : List (α × β)) (f : β → γ) :
    List.lookup name bindings = none →
      List.lookup name (bindings.map fun p => (p.1, f p.2)) = none := by
  intro h
  rw [List.lookup_eq_none_iff] at h ⊢
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases q with ⟨x, tx⟩
  exact h (x, tx) hq

private theorem deBruijnSubst_typeOf (k : Nat) (repl : List SemanticT) (ty : PrimType) :
    deBruijnSubst k repl (typeOf ty) = typeOf ty := by
  cases ty with
  | boolT => simp [typeOf, Tbool, deBruijnSubst, deBruijnSubstList_eq_map]
  | intT => simp [typeOf, Tint, deBruijnSubst, deBruijnSubstList_eq_map]
  | charT => simp [typeOf, Tchar, deBruijnSubst, deBruijnSubstList_eq_map]
  | strT => simp [typeOf, Tstring, deBruijnSubst, deBruijnSubstList_eq_map]
  | wordT w =>
    cases w with
    | w8 => simp [typeOf, Tword8, deBruijnSubst, deBruijnSubstList_eq_map]
    | w64 => simp [typeOf, Tword64, deBruijnSubst, deBruijnSubstList_eq_map]
  | float64T => simp [typeOf, Tdouble, deBruijnSubst, deBruijnSubstList_eq_map]

private theorem typeOpSubst (k : Nat) (repl : List SemanticT) (op : Op)
    (ts : List SemanticT) (t : SemanticT) (h : typeOp op ts t) :
    typeOp op (ts.map (deBruijnSubst k repl)) (deBruijnSubst k repl t) := by
  unfold typeOp at h
  repeat split at h
  all_goals simp_all [typeOp, deBruijnSubst, deBruijnSubstList_eq_map,
    deBruijnSubst_typeOf, Tfn, Tref, Ttup, Tlist, Tarray, Tvector, Tbool, Tint,
    Tchar, Tstring, Tword8, Tword64, Tword8array]
  all_goals try
    intro a ha
    rw [h.1 a ha, deBruijnSubst_typeOf]
  all_goals try (rw [← h.1, h.2.2.1, deBruijnSubst_typeOf])
  all_goals try
    first
    | (rcases h.2 with ⟨t2, rfl⟩
       exact ⟨deBruijnSubst k repl t2,
         by simp [deBruijnSubst, deBruijnSubstList_eq_map]⟩)
    | (rw [← h.2]
       simp [deBruijnSubst, deBruijnSubstList_eq_map])

private theorem typeE_subst_E (tenv : TypeEnv) (tenvE2 : TenvValExp)
    (b : TenvValExp) (e : AstHOL.Exp) (t : SemanticT)
    (h : TypeE tenv b e t) :
    ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
      (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeE tenv (substLocalEnv tenvE2 targs tvs tenvE1) e
        (deBruijnSubst (numTvs tenvE1) targs' t) := by
  refine @TypeE.rec tenv
    (fun b e t _ => ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeE tenv (substLocalEnv tenvE2 targs tvs tenvE1) e
        (deBruijnSubst (numTvs tenvE1) targs' t))
    (fun b es ts _ => ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeEs tenv (substLocalEnv tenvE2 targs tvs tenvE1) es
        (ts.map (deBruijnSubst (numTvs tenvE1) targs')))
    (fun b funs bindings _ => ∀ (tenvE1 : TenvValExp) (targs : List SemanticT)
        (tvs : Nat) (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeFuns tenv (substLocalEnv tenvE2 targs tvs tenvE1) funs
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst (numTvs tenvE1) targs' t)))
    (fun b input output clauses _ => ∀ (tenvE1 : TenvValExp) (targs : List SemanticT)
        (tvs : Nat) (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeBranches tenv (substLocalEnv tenvE2 targs tvs tenvE1)
        (deBruijnSubst (numTvs tenvE1) targs' input)
        (deBruijnSubst (numTvs tenvE1) targs' output) clauses)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ b e t h
  case refine_1 =>
    intro localEnv n tenvE1 targs tvs targs' _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using
      TypeE.intLit tenv (substLocalEnv tenvE2 targs tvs tenvE1) n
  case refine_2 =>
    intro localEnv c tenvE1 targs tvs targs' _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using
      TypeE.charLit tenv (substLocalEnv tenvE2 targs tvs tenvE1) c
  case refine_3 =>
    intro localEnv str tenvE1 targs tvs targs' _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using
      TypeE.stringLit tenv (substLocalEnv tenvE2 targs tvs tenvE1) str
  case refine_4 =>
    intro localEnv w tenvE1 targs tvs targs' _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using
      TypeE.word8Lit tenv (substLocalEnv tenvE2 targs tvs tenvE1) w
  case refine_5 =>
    intro localEnv w tenvE1 targs tvs targs' _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using
      TypeE.word64Lit tenv (substLocalEnv tenvE2 targs tvs tenvE1) w
  case refine_6 =>
    intro localEnv w tenvE1 targs tvs targs' _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using
      TypeE.float64Lit tenv (substLocalEnv tenvE2 targs tvs tenvE1) w
  case refine_7 =>
    intro localEnv e t free typed ih tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    rw [htargs'] at hchild ⊢
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv, numTvs_envEq _ _ _ hnum]
    have hfree' : checkFreevars (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) [] 
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t) = true := by
      rw [numTvs_substLocalEnv _ _ _ _ hnum]
      exact checkFreevarsLem (numTvs localEnv) [] t free targs
        (numTvs tenvE1) tvs ⟨hlenB, htargsfree⟩
    refine TypeE.raise tenv _ e _ hfree' ?_
    simpa [deBruijnSubst, deBruijnSubstList] using hchild

  case refine_8 =>
    intro localEnv e clauses t typed nonempty branches ih ihB tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    have hbranches := ihB tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hchild hbranches ⊢
    have hbranches' : TypeBranches tenv (substLocalEnv tenvE2 targs tvs tenvE1)
        (.app [] 3)
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t) clauses := by
      simpa [deBruijnSubst, deBruijnSubstList] using hbranches
    simpa [deBruijnSubst, deBruijnSubstList] using
      (TypeE.handle tenv (substLocalEnv tenvE2 targs tvs tenvE1) e clauses
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
        hchild nonempty hbranches')
  case refine_9 =>
    intro localEnv name es params id args types free arity typed lookup ih
      tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, _, hctor, _, _, htargsfree, heqenv, htargs'⟩ := hprem
    rw [htargs'] at hchild ⊢
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv, numTvs_envEq _ _ _ hnum]
    have hfree' : (args.map (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))))).all
        (checkFreevars (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) []) = true := by
      rw [numTvs_substLocalEnv _ _ _ _ hnum, List.all_eq_true]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact checkFreevarsLem (numTvs localEnv) [] a
        (List.all_eq_true.mp free a ha) targs (numTvs tenvE1) tvs ⟨hlenB, htargsfree⟩
    have harity' : params.length =
        (args.map (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))))).length := by
      rw [List.length_map]
      exact arity
    have hctorList := tenvCtorOk_lookup tenv.c name params types id
      ⟨hctor, nsLookup_classical _ _ _ lookup⟩
    have htyped' := typeSubstMap_deBruijnSubst_list types params args
      (targs.map (deBruijnInc 0 (numTvs tenvE1))) (numTvs tenvE1)
      arity hctorList
    rw [htyped'] at hchild
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using
      (TypeE.constructor tenv (substLocalEnv tenvE2 targs tvs tenvE1)
        name es params id
        (args.map (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))))) types
        hfree' harity' hchild lookup)
  case refine_10 =>
    intro localEnv es types typed ih tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hchild ⊢
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using
      (TypeE.tuple tenv (substLocalEnv tenvE2 targs tvs tenvE1) es
        (types.map (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))))) hchild)

  case refine_11 =>
    intro localEnv name t args tvars arity free lookup tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    rw [htargs'] at ⊢
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv]
      exact numTvs_envEq tenvE1 targs tenvE2 hnum
    let args' : List SemanticT :=
      args.map (deBruijnSubst (numTvs tenvE1) (targs.map (deBruijnInc 0 (numTvs tenvE1))))
    have harity' : tvars = args'.length := by
      simp only [args', List.length_map]
      exact arity
    have hfree' : args'.all
        (checkFreevars (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) []) = true := by
      rw [numTvs_substLocalEnv tenvE2 targs tvs tenvE1 hnum, List.all_eq_true]
      intro x hx
      simp only [args', List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact typeESubstLem3 (numTvs localEnv) [] a (List.all_eq_true.mp free a ha)
        tvs targs (numTvs tenvE1) ⟨hlenB, htargsfree⟩
    cases hlv : lookupVarE name localEnv with
    | some val =>
      obtain ⟨tvars0, t0⟩ := val
      have hlookupEq := lookup
      simp [lookupVar, hlv] at hlookupEq
      obtain ⟨htv, ht0⟩ := hlookupEq
      subst tvars0
      subst t0
      cases name with
      | long m n => simp [lookupVarE] at hlv
      | short nm =>
        have hlvShort : tveLookup nm 0 localEnv = some (tvars, t) := by
          simpa [lookupVarE] using hlv
        have hlvMerged : tveLookup nm 0
            (dbMerge tenvE1 (bindTvar targs.length tenvE2)) = some (tvars, t) := by
          simpa [heqenv] using hlvShort
        have hsplit := (tveLookup_dbMerge_some nm 0 tenvE1
          (bindTvar targs.length tenvE2) tvars t).mp hlvMerged
        rcases hsplit with hE1 | ⟨hnoneE1, hE2⟩
        · let tsub : SemanticT := deBruijnSubst (tvars + 0 + numTvs tenvE1)
            (targs.map (deBruijnInc 0 (tvars + 0 + numTvs tenvE1))) t
          have hsub := tveLookup_subst_some nm tenvE1 targs tvars t 0 hE1
          have hsubMerged : tveLookup nm 0
              (substLocalEnv tenvE2 targs tvs tenvE1) = some (tvars, tsub) := by
            unfold substLocalEnv
            exact (tveLookup_dbMerge_some nm 0 (deBruijnSubstTenvE targs tenvE1)
              (bindTvar tvs tenvE2) tvars tsub).mpr (Or.inl hsub)
          have hlookupTarget : lookupVar (.short nm) (substLocalEnv tenvE2 targs tvs tenvE1)
              tenv = some (tvars, tsub) := by
            simp [lookupVar, lookupVarE, hsubMerged]
          have hEq : deBruijnSubst 0 args' tsub =
              deBruijnSubst (numTvs tenvE1)
                (targs.map (deBruijnInc 0 (numTvs tenvE1)))
                (deBruijnSubst 0 args t) := by
            have hidx : tvars + numTvs tenvE1 = args.length + numTvs tenvE1 := by
              omega
            have hlem := (typeESubstLem7 (α := Unit) (β := Unit)
              (γ := Unit) (δ := Unit)).1 t (numTvs tenvE1) args targs () ()
            simpa [args', tsub, hidx] using hlem.symm
          have hvar := TypeE.var tenv (substLocalEnv tenvE2 targs tvs tenvE1) (.short nm)
            tsub args' tvars harity' hfree' hlookupTarget
          rw [hEq] at hvar
          exact hvar
        · have hE2' : tveLookup nm (numTvs tenvE1 + targs.length) tenvE2 =
              some (tvars, t) := by
            rw [Nat.add_zero, bindTvar_rewrites.2.2.2.2.2.1] at hE2
            exact hE2
          have hokM : tenvValExpOk (dbMerge tenvE1 (bindTvar targs.length tenvE2)) := by
            simpa [heqenv] using hok
          have hokBind : tenvValExpOk (bindTvar targs.length tenvE2) :=
            tenvValExpOk_dbMerge _ _ hokM
          have hokE2 : tenvValExpOk tenvE2 :=
            (bindTvar_rewrites.2.2.2.2.2.2.1 targs.length tenvE2).mp hokBind
          have hnoneSub : tveLookup nm 0 (deBruijnSubstTenvE targs tenvE1) = none := by
            rw [tveLookup_subst_none]
            exact hnoneE1
          have hzeroE2 : tveLookup nm 0 tenvE2 = some (tvars, t) :=
            (tveLookup_no_tvs (numTvs tenvE1 + targs.length) tvars tenvE2 nm t
              ⟨hokE2, hnum⟩).mp hE2'
          have hAtTarget : tveLookup nm (numTvs tenvE1 + tvs) tenvE2 =
              some (tvars, t) :=
            (tveLookup_no_tvs (numTvs tenvE1 + tvs) tvars tenvE2 nm t
              ⟨hokE2, hnum⟩).mpr hzeroE2
          have hBindTarget : tveLookup nm
              (numTvs (deBruijnSubstTenvE targs tenvE1) + 0)
              (bindTvar tvs tenvE2) = some (tvars, t) := by
            rw [numTvs_deBruijnSubstTenvE, Nat.add_zero,
              bindTvar_rewrites.2.2.2.2.2.1]
            exact hAtTarget
          have hTargetLookup : tveLookup nm 0
              (substLocalEnv tenvE2 targs tvs tenvE1) = some (tvars, t) := by
            unfold substLocalEnv
            exact (tveLookup_dbMerge_some nm 0 (deBruijnSubstTenvE targs tenvE1)
              (bindTvar tvs tenvE2) tvars t).mpr (Or.inr ⟨hnoneSub, hBindTarget⟩)
          have hlookupTarget : lookupVar (.short nm) (substLocalEnv tenvE2 targs tvs tenvE1)
              tenv = some (tvars, t) := by
            simp [lookupVar, lookupVarE, hTargetLookup]
          have hfreeT : checkFreevars args.length [] t = true := by
            have hft := tveLookup_freevars nm (numTvs tenvE1 + targs.length)
              tenvE2 tvars t ⟨hokE2, hnum, hE2'⟩
            simpa [arity] using hft
          have h2 := (deBruijnSubst2 (α := Unit) (β := Unit)).1 t
            (numTvs tenvE1) args targs () hfreeT
          have hEq : deBruijnSubst 0 args' t =
              deBruijnSubst (numTvs tenvE1)
                (targs.map (deBruijnInc 0 (numTvs tenvE1)))
                (deBruijnSubst 0 args t) := by
            simpa [args'] using h2.symm
          have hvar := TypeE.var tenv (substLocalEnv tenvE2 targs tvs tenvE1) (.short nm)
            t args' tvars harity' hfree' hlookupTarget
          rw [hEq] at hvar
          exact hvar
    | none =>
      have hlookupGlobal : nsLookup tenv.v name = some (tvars, t) := by
        simpa [lookupVar, hlv] using lookup
      have hnoneTarget : lookupVarE name (substLocalEnv tenvE2 targs tvs tenvE1) = none := by
        cases name with
        | long m n => simp [lookupVarE]
        | short nm =>
          have hOrig : tveLookup nm 0 localEnv = none := by
            simpa [lookupVarE] using hlv
          have hOrigMerged : tveLookup nm 0
              (dbMerge tenvE1 (bindTvar targs.length tenvE2)) = none := by
            simpa [heqenv] using hOrig
          have hparts := (tveLookup_dbMerge_none nm 0 tenvE1
            (bindTvar targs.length tenvE2)).mp hOrigMerged
          obtain ⟨hnoneE1, hnoneBind⟩ := hparts
          have hnoneE2 : tveLookup nm (numTvs tenvE1 + targs.length) tenvE2 = none := by
            rw [Nat.add_zero, bindTvar_rewrites.2.2.2.2.2.1] at hnoneBind
            exact hnoneBind
          have hzeroE2 : tveLookup nm 0 tenvE2 = none :=
            (tveLookup_inc_none nm (numTvs tenvE1 + targs.length) tenvE2).mp hnoneE2
          have hnoneSub : tveLookup nm 0 (deBruijnSubstTenvE targs tenvE1) = none := by
            rw [tveLookup_subst_none]
            exact hnoneE1
          have hAtTarget : tveLookup nm (numTvs tenvE1 + tvs) tenvE2 = none :=
            (tveLookup_inc_none nm (numTvs tenvE1 + tvs) tenvE2).mpr hzeroE2
          have hBindNone : tveLookup nm
              (numTvs (deBruijnSubstTenvE targs tenvE1) + 0)
              (bindTvar tvs tenvE2) = none := by
            rw [numTvs_deBruijnSubstTenvE, Nat.add_zero,
              bindTvar_rewrites.2.2.2.2.2.1]
            exact hAtTarget
          have hMergedNone : tveLookup nm 0 (substLocalEnv tenvE2 targs tvs tenvE1) = none := by
            unfold substLocalEnv
            exact (tveLookup_dbMerge_none nm 0 (deBruijnSubstTenvE targs tenvE1)
              (bindTvar tvs tenvE2)).mpr ⟨hnoneSub, hBindNone⟩
          simpa [lookupVarE] using hMergedNone
      have hlookupTarget : lookupVar name (substLocalEnv tenvE2 targs tvs tenvE1) tenv =
          some (tvars, t) := by
        simp [lookupVar, hnoneTarget, hlookupGlobal]
      have hvalFree : checkFreevars tvars [] t = true := by
        have hcls := nsLookup_classical tenv.v name (tvars, t) hlookupGlobal
        have hvalNS := hval
        simp only [tenvValOk] at hvalNS
        exact @nsLookup_nsAll MlString MlString (Nat × SemanticT)
          (Classical.typeDecidableEq MlString) (Classical.typeDecidableEq MlString)
          tenv.v name (fun _ entry => checkFreevars entry.1 [] entry.2 = true)
          (tvars, t) ⟨hvalNS, hcls⟩
      have hfreeT : checkFreevars args.length [] t = true := by
        simpa [arity] using hvalFree
      have h2 := (deBruijnSubst2 (α := Unit) (β := Unit)).1 t
        (numTvs tenvE1) args targs () hfreeT
      have hEq : deBruijnSubst 0 args' t =
          deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1)))
            (deBruijnSubst 0 args t) := by
        simpa [args'] using h2.symm
      have hvar := TypeE.var tenv (substLocalEnv tenvE2 targs tvs tenvE1) name
        t args' tvars harity' hfree' hlookupTarget
      rw [hEq] at hvar
      exact hvar

  case refine_13 =>
    intro localEnv op es ts t typed operator free ih tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    rw [htargs'] at hchild ⊢
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv]
      exact numTvs_envEq tenvE1 targs tenvE2 hnum
    have hoperator := typeOpSubst (numTvs tenvE1) (targs.map (deBruijnInc 0 (numTvs tenvE1)))
      op ts t operator
    have hfree' : checkFreevars
        (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) []
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t) = true := by
      rw [numTvs_substLocalEnv tenvE2 targs tvs tenvE1 hnum]
      exact typeESubstLem3 (numTvs localEnv) [] t free tvs targs
        (numTvs tenvE1) ⟨hlenB, htargsfree⟩
    exact TypeE.app tenv (substLocalEnv tenvE2 targs tvs tenvE1) op es
      (ts.map (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1)))))
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
      hchild hoperator hfree'

  case refine_12 =>
    intro localEnv name body t₁ t₂ free typed ih tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    have hokChild : tenvValExpOk (.bindName name 0 t₁ localEnv) := by
      simp only [tenvValExpOk, Nat.zero_add]
      exact ⟨free, hok⟩
    have heqChild : (.bindName name 0 t₁ localEnv) =
        dbMerge (.bindName name 0 t₁ tenvE1) (bindTvar targs.length tenvE2) := by
      rw [heqenv]
      rfl
    have hpremChild :
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk (.bindName name 0 t₁ localEnv) ∧
        targs.all (checkFreevars tvs []) = true ∧
        (.bindName name 0 t₁ localEnv) =
          dbMerge (.bindName name 0 t₁ tenvE1) (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs (.bindName name 0 t₁ tenvE1))) := by
      exact ⟨hnum, habbrev, hctor, hval, hokChild, htargsfree, heqChild, htargs'⟩
    have hchild := ih (.bindName name 0 t₁ tenvE1) targs tvs targs' hpremChild
    rw [htargs'] at hchild ⊢
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv, numTvs_envEq _ _ _ hnum]
    have hfree' : checkFreevars (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) []
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁) = true := by
      rw [numTvs_substLocalEnv _ _ _ _ hnum]
      exact checkFreevarsLem (numTvs localEnv) [] t₁ free targs
        (numTvs tenvE1) tvs ⟨hlenB, htargsfree⟩
    have hchild' : TypeE tenv
        (.bindName name 0
          (deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
          (substLocalEnv tenvE2 targs tvs tenvE1)) body
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂) := by
      simpa [substLocalEnv, deBruijnSubstTenvE, dbMerge, numTvs] using hchild
    simpa [deBruijnSubst, deBruijnSubstList] using
      (TypeE.fn tenv (substLocalEnv tenvE2 targs tvs tenvE1) name body
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂)
        hfree' hchild')

  case refine_14 =>
    intro localEnv op e₁ e₂ first second ih1 ih2 tenvE1 targs tvs targs' hprem
    have h1 := ih1 tenvE1 targs tvs targs' hprem
    have h2 := ih2 tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at h1 h2 ⊢
    have h1' : TypeE tenv (substLocalEnv tenvE2 targs tvs tenvE1) e₁ (.app [] 1) := by
      simpa [deBruijnSubst, deBruijnSubstList] using h1
    have h2' : TypeE tenv (substLocalEnv tenvE2 targs tvs tenvE1) e₂ (.app [] 1) := by
      simpa [deBruijnSubst, deBruijnSubstList] using h2
    simpa [deBruijnSubst, deBruijnSubstList] using
      (TypeE.log tenv (substLocalEnv tenvE2 targs tvs tenvE1) op e₁ e₂ h1' h2')
  case refine_15 =>
    intro localEnv guard yes no t condition thenBranch elseBranch
      ihCond ihThen ihElse tenvE1 targs tvs targs' hprem
    have hc := ihCond tenvE1 targs tvs targs' hprem
    have ht := ihThen tenvE1 targs tvs targs' hprem
    have he := ihElse tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hc ht he ⊢
    have hc' : TypeE tenv (substLocalEnv tenvE2 targs tvs tenvE1) guard (.app [] 1) := by
      simpa [deBruijnSubst, deBruijnSubstList] using hc
    exact TypeE.if_ tenv (substLocalEnv tenvE2 targs tvs tenvE1) guard yes no _
      hc' ht he
  case refine_16 =>
    intro localEnv e clauses t₁ t₂ typed nonempty branches ih ihB
      tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    have hbranches := ihB tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hchild hbranches ⊢
    exact TypeE.match_ tenv (substLocalEnv tenvE2 targs tvs tenvE1) e clauses
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂)
      hchild nonempty hbranches

  case refine_17 =>
    intro localEnv name e₁ e₂ t₁ t₂ value body ih1 ih2
      tenvE1 targs tvs targs' hprem
    have hpremKeep := hprem
    obtain ⟨hnum, habbrev, hctor, hvalok, hok, htargsfree, heqenv, htargs'⟩ := hprem
    have hval := ih1 tenvE1 targs tvs targs' hpremKeep
    rw [htargs'] at hval ⊢
    have hval' : TypeE tenv (substLocalEnv tenvE2 targs tvs tenvE1) e₁
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁) := hval
    cases name with
    | none =>
      have hbody := ih2 tenvE1 targs tvs targs' hpremKeep
      rw [htargs'] at hbody
      exact TypeE.let_ tenv (substLocalEnv tenvE2 targs tvs tenvE1) none e₁ e₂
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂)
        hval' hbody
    | some nm =>
      have hfree1 : checkFreevars (numTvs localEnv) [] t₁ = true :=
        typeEFreevars.1 tenv localEnv e₁ t₁ value ⟨hok, hvalok⟩
      have hokChild : tenvValExpOk (.bindName nm 0 t₁ localEnv) := by
        simp only [tenvValExpOk, Nat.zero_add]
        exact ⟨hfree1, hok⟩
      have heqChild : (.bindName nm 0 t₁ localEnv) =
          dbMerge (.bindName nm 0 t₁ tenvE1) (bindTvar targs.length tenvE2) := by
        rw [heqenv]
        rfl
      have hpremChild :
          numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
          tenvValOk tenv.v ∧ tenvValExpOk (.bindName nm 0 t₁ localEnv) ∧
          targs.all (checkFreevars tvs []) = true ∧
          (.bindName nm 0 t₁ localEnv) =
            dbMerge (.bindName nm 0 t₁ tenvE1) (bindTvar targs.length tenvE2) ∧
          targs' = targs.map (deBruijnInc 0 (numTvs (.bindName nm 0 t₁ tenvE1))) := by
        exact ⟨hnum, habbrev, hctor, hvalok, hokChild, htargsfree, heqChild, htargs'⟩
      have hbody := ih2 (.bindName nm 0 t₁ tenvE1) targs tvs targs' hpremChild
      rw [htargs'] at hbody
      have hbody' : TypeE tenv
          (.bindName nm 0
            (deBruijnSubst (numTvs tenvE1)
              (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
            (substLocalEnv tenvE2 targs tvs tenvE1)) e₂
          (deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂) := by
        simpa [substLocalEnv, deBruijnSubstTenvE, dbMerge, numTvs] using hbody
      exact TypeE.let_ tenv (substLocalEnv tenvE2 targs tvs tenvE1) (some nm) e₁ e₂
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂)
        hval' hbody' 

  case refine_18 =>
    intro localEnv funs e t bindings functions body ihFuncs ihBody
      tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hvalok, hok, htargsfree, heqenv, htargs'⟩ := hprem
    have hokChild : tenvValExpOk (bindVarList 0 bindings localEnv) :=
      tenvValExpOkBvlFuns funs bindings tenv bindings () localEnv ⟨functions, hok⟩
    have heqChild : bindVarList 0 bindings localEnv =
        dbMerge (bindVarList 0 bindings tenvE1) (bindTvar targs.length tenvE2) := by
      rw [heqenv, bindVarList_dbMerge]
    have hpremChild :
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk (bindVarList 0 bindings localEnv) ∧
        targs.all (checkFreevars tvs []) = true ∧
        bindVarList 0 bindings localEnv =
          dbMerge (bindVarList 0 bindings tenvE1) (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs (bindVarList 0 bindings tenvE1))) := by
      rw [numTvs_bindVarList]
      exact ⟨hnum, habbrev, hctor, hvalok, hokChild, htargsfree, heqChild, htargs'⟩
    have hf := ihFuncs (bindVarList 0 bindings tenvE1) targs tvs targs' hpremChild
    have hb := ihBody (bindVarList 0 bindings tenvE1) targs tvs targs' hpremChild
    rw [htargs'] at hf hb ⊢
    have hlocalEq :
        substLocalEnv tenvE2 targs tvs (bindVarList 0 bindings tenvE1) =
          bindVarList 0 (bindings.map fun (x, t) =>
            (x, deBruijnSubst (numTvs tenvE1)
              (targs.map (deBruijnInc 0 (numTvs tenvE1))) t))
            (substLocalEnv tenvE2 targs tvs tenvE1) := by
      simp only [substLocalEnv, deBruijnSubstTenvE_bvl, Nat.zero_add,
        dbMerge_bvl]
    rw [hlocalEq] at hf hb
    rw [numTvs_bindVarList] at hf hb
    exact TypeE.letrec tenv (substLocalEnv tenvE2 targs tvs tenvE1) funs e
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
      (bindings.map fun (x, t) =>
        (x, deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t))
      hf hb
  case refine_19 =>
    intro localEnv e ast free names typed ih tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    obtain ⟨_, habbrev, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hchild ⊢
    have hfree0 := checkFreevarsTypeNameSubst [] ast 0 tenv.t
      ⟨habbrev, names, free⟩
    have hfreeInc := checkFreevarsAdd 0 [] (typeNameSubst tenv.t ast) hfree0
      (numTvs tenvE1) (Nat.zero_le _)
    have hsubstId := nil_deBruijnSubst (numTvs tenvE1)
      (targs.map (deBruijnInc 0 (numTvs tenvE1))) (typeNameSubst tenv.t ast)
      hfreeInc
    rw [hsubstId] at hchild ⊢
    exact TypeE.annotation tenv (substLocalEnv tenvE2 targs tvs tenvE1)
      e ast free names hchild
  case refine_20 =>
    intro localEnv e loc t typed ih tenvE1 targs tvs targs' hprem
    have hchild := ih tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hchild ⊢
    exact TypeE.location tenv (substLocalEnv tenvE2 targs tvs tenvE1) e loc _ hchild

  case refine_21 =>
    intro localEnv tenvE1 targs tvs targs' _hprem
    simpa using TypeEs.nil tenv (substLocalEnv tenvE2 targs tvs tenvE1)

  case refine_22 =>
    intro localEnv e es t ts head tail ihHead ihTail tenvE1 targs tvs targs' hprem
    have hh := ihHead tenvE1 targs tvs targs' hprem
    have ht := ihTail tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hh ht ⊢
    exact TypeEs.cons tenv (substLocalEnv tenvE2 targs tvs tenvE1) e es
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
      (ts.map (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))))) hh ht

  case refine_23 =>
    intro localEnv tenvE1 targs tvs targs' _hprem
    simpa using TypeFuns.nil tenv (substLocalEnv tenvE2 targs tvs tenvE1)

  case refine_24 =>
    intro localEnv name arg body funs bindings t₁ t₂ free typed tail unique
      ihBody ihTail tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    rw [htargs'] at ⊢
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv]
      exact numTvs_envEq tenvE1 targs tenvE2 hnum
    have hfree' : checkFreevars
        (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) []
        (.app [deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁,
          deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂] 4) = true := by
      rw [numTvs_substLocalEnv tenvE2 targs tvs tenvE1 hnum]
      have h := typeESubstLem3 (numTvs localEnv) [] (.app [t₁, t₂] 4) free
        tvs targs (numTvs tenvE1) ⟨hlenB, htargsfree⟩
      simpa [deBruijnSubst, deBruijnSubstList_eq_map] using h
    have hfreeT1 : checkFreevars (numTvs localEnv) [] t₁ = true := by
      have hf := free
      simp [checkFreevars, checkFreevarsList] at hf
      exact hf.1
    have hokChild : tenvValExpOk (.bindName arg 0 t₁ localEnv) := by
      simp only [tenvValExpOk, Nat.zero_add]
      exact ⟨by simpa using hfreeT1, hok⟩
    have heqChild : (.bindName arg 0 t₁ localEnv) =
        dbMerge (.bindName arg 0 t₁ tenvE1) (bindTvar targs.length tenvE2) := by
      rw [heqenv]
      rfl
    have hpremChild : numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧
        tenvCtorOk tenv.c ∧ tenvValOk tenv.v ∧
        tenvValExpOk (.bindName arg 0 t₁ localEnv) ∧
        targs.all (checkFreevars tvs []) = true ∧
        (.bindName arg 0 t₁ localEnv) =
          dbMerge (.bindName arg 0 t₁ tenvE1) (bindTvar targs.length tenvE2) ∧
        targs.map (deBruijnInc 0 (numTvs tenvE1)) =
          targs.map (deBruijnInc 0 (numTvs (.bindName arg 0 t₁ tenvE1))) := by
      exact ⟨hnum, habbrev, hctor, hval, hokChild, htargsfree, heqChild, rfl⟩
    have hbody := ihBody (.bindName arg 0 t₁ tenvE1) targs tvs
      (targs.map (deBruijnInc 0 (numTvs tenvE1))) hpremChild
    have htail := ihTail tenvE1 targs tvs
      (targs.map (deBruijnInc 0 (numTvs tenvE1)))
      ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, rfl⟩
    have hbody' : TypeE tenv
        (.bindName arg 0
          (deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
          (substLocalEnv tenvE2 targs tvs tenvE1)) body
        (deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂) := by
      simpa [substLocalEnv, deBruijnSubstTenvE, dbMerge, numTvs] using hbody
    have htail' : TypeFuns tenv (substLocalEnv tenvE2 targs tvs tenvE1) funs
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst (numTvs tenvE1)
            (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)) := by
      simpa using htail
    let bindings' := bindings.map fun (x, t) =>
      (x, deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
    have hunique' : List.lookup name bindings' = none :=
      lookup_map_snd_none name bindings
        (fun t => deBruijnSubst (numTvs tenvE1)
          (targs.map (deBruijnInc 0 (numTvs tenvE1))) t) unique
    have hcons := TypeFuns.cons tenv (substLocalEnv tenvE2 targs tvs tenvE1)
      name arg body funs bindings'
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₁)
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t₂)
      hfree' hbody' htail' hunique'
    simpa [bindings', deBruijnSubst, deBruijnSubstList_eq_map] using hcons

  case refine_25 =>
    intro localEnv input output tenvE1 targs tvs targs' _hprem
    simpa using TypeBranches.nil tenv (substLocalEnv tenvE2 targs tvs tenvE1)
      (deBruijnSubst (numTvs tenvE1) targs' input)
      (deBruijnSubst (numTvs tenvE1) targs' output)

  case refine_26 =>
    intro localEnv input output p body rest bindings distinct pattern expression tail
      ihExpr ihTail tenvE1 targs tvs targs' hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv]
      exact numTvs_envEq tenvE1 targs tenvE2 hnum
    let bindings' := bindings.map fun (x, t) =>
      (x, deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
    have hpattern : TypeP
        (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) tenv p
        (deBruijnSubst (numTvs tenvE1) targs' input)
        bindings' := by
      have h := type_p_subst.1 (numTvs localEnv) tenv p input
        bindings pattern targs' (numTvs tenvE1) tvs targs
        ⟨habbrev, hctor, hlenB, htargsfree, htargs'⟩
      simpa [bindings', numTvs_substLocalEnv tenvE2 targs tvs tenvE1 hnum, htargs'] using h
    have hfreeBody : (bindings.map Prod.snd).all
        (checkFreevars (numTvs localEnv) []) = true := by
      have hp := typePFreevars.1 (numTvs localEnv) tenv p input bindings pattern
      exact hp.2
    have hokChild : tenvValExpOk (bindVarList 0 bindings localEnv) :=
      tenvValExpOkBvl localEnv bindings ⟨hok, hfreeBody⟩
    have heqChild : bindVarList 0 bindings localEnv =
        dbMerge (bindVarList 0 bindings tenvE1) (bindTvar targs.length tenvE2) := by
      rw [heqenv, bindVarList_dbMerge]
    have hpremChild : numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧
        tenvCtorOk tenv.c ∧ tenvValOk tenv.v ∧
        tenvValExpOk (bindVarList 0 bindings localEnv) ∧
        targs.all (checkFreevars tvs []) = true ∧
        bindVarList 0 bindings localEnv =
          dbMerge (bindVarList 0 bindings tenvE1) (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs (bindVarList 0 bindings tenvE1))) := by
      rw [numTvs_bindVarList]
      exact ⟨hnum, habbrev, hctor, hval, hokChild, htargsfree, heqChild, htargs'⟩
    have hexpr := ihExpr (bindVarList 0 bindings tenvE1) targs tvs
      targs' hpremChild
    have hlocalEq :
        substLocalEnv tenvE2 targs tvs (bindVarList 0 bindings tenvE1) =
          bindVarList 0 bindings' (substLocalEnv tenvE2 targs tvs tenvE1) := by
      simp only [bindings', substLocalEnv, deBruijnSubstTenvE_bvl,
        Nat.zero_add, dbMerge_bvl]
    rw [hlocalEq, numTvs_bindVarList] at hexpr
    have htail := ihTail tenvE1 targs tvs targs'
      ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩
    exact TypeBranches.cons tenv (substLocalEnv tenvE2 targs tvs tenvE1)
      (deBruijnSubst (numTvs tenvE1) targs' input)
      (deBruijnSubst (numTvs tenvE1) targs' output)
      p body rest bindings' distinct hpattern hexpr htail

private theorem typeE_subst_Es (tenv : TypeEnv) (tenvE2 : TenvValExp)
    (b : TenvValExp) (es : List AstHOL.Exp) (ts : List SemanticT)
    (h : TypeEs tenv b es ts) :
    ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
      (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeEs tenv (substLocalEnv tenvE2 targs tvs tenvE1) es
        (ts.map (deBruijnSubst (numTvs tenvE1) targs')) := by
  refine @TypeEs.rec tenv
    (fun _ _ _ _ => True)
    (fun b es ts _ =>
      ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk b ∧
        targs.all (checkFreevars tvs []) = true ∧
        b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
        TypeEs tenv (substLocalEnv tenvE2 targs tvs tenvE1) es
          (ts.map (deBruijnSubst (numTvs tenvE1) targs')))
    (fun _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ b es ts h
  all_goals try
    repeat intro
    trivial
  case refine_21 =>
    intro localEnv tenvE1 targs tvs targs' _hprem
    simpa using TypeEs.nil tenv (substLocalEnv tenvE2 targs tvs tenvE1)
  case refine_22 =>
    intro localEnv e es t ts head tail _ihHead ihTail tenvE1 targs tvs targs' hprem
    have hh := typeE_subst_E tenv tenvE2 localEnv e t head tenvE1 targs tvs targs' hprem
    have ht := ihTail tenvE1 targs tvs targs' hprem
    obtain ⟨_, _, _, _, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hh ht ⊢
    exact TypeEs.cons tenv (substLocalEnv tenvE2 targs tvs tenvE1) e es
      (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))) t)
      (ts.map (deBruijnSubst (numTvs tenvE1)
        (targs.map (deBruijnInc 0 (numTvs tenvE1))))) hh ht

private theorem typeE_subst_Funs (tenv : TypeEnv) (tenvE2 : TenvValExp)
    (b : TenvValExp) (funs : List (MlString × MlString × AstHOL.Exp))
    (bindings : List (MlString × SemanticT))
    (h : TypeFuns tenv b funs bindings) :
    ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
      (targs' : List SemanticT),
      numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk b ∧
      targs.all (checkFreevars tvs []) = true ∧
      b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
      targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
      TypeFuns tenv (substLocalEnv tenvE2 targs tvs tenvE1) funs
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst (numTvs tenvE1) targs' t)) := by
  refine @TypeFuns.rec tenv
    (fun _ _ _ _ => True)
    (fun _ _ _ _ => True)
    (fun b funs bindings _ =>
      ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk b ∧
        targs.all (checkFreevars tvs []) = true ∧
        b = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
        TypeFuns tenv (substLocalEnv tenvE2 targs tvs tenvE1) funs
          (bindings.map fun (x, t) =>
            (x, deBruijnSubst (numTvs tenvE1) targs' t)))
    (fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ b funs bindings h
  all_goals try
    repeat intro
    trivial
  case refine_23 =>
    intro localEnv tenvE1 targs tvs targs' _hprem
    simpa using TypeFuns.nil tenv (substLocalEnv tenvE2 targs tvs tenvE1)
  case refine_24 =>
    intro localEnv name arg body funs bindings t₁ t₂ free typed tail unique
      _ihTyped ihTail tenvE1 targs tvs targs' hprem
    have hpremKeep := hprem
    obtain ⟨hnum, habbrev, hctor, hval, hok, htargsfree, heqenv, htargs'⟩ := hprem
    have hlenB : numTvs localEnv = numTvs tenvE1 + targs.length := by
      rw [heqenv]
      exact numTvs_envEq tenvE1 targs tenvE2 hnum
    have hfree' : checkFreevars
        (numTvs (substLocalEnv tenvE2 targs tvs tenvE1)) []
        (.app [deBruijnSubst (numTvs tenvE1) targs' t₁,
          deBruijnSubst (numTvs tenvE1) targs' t₂] 4) = true := by
      rw [numTvs_substLocalEnv tenvE2 targs tvs tenvE1 hnum]
      have h := typeESubstLem3 (numTvs localEnv) [] (.app [t₁, t₂] 4) free
        tvs targs (numTvs tenvE1) ⟨hlenB, htargsfree⟩
      simpa [deBruijnSubst, deBruijnSubstList_eq_map, htargs'] using h
    have hfreeT1 : checkFreevars (numTvs localEnv) [] t₁ = true := by
      have hf := free
      simp [checkFreevars, checkFreevarsList] at hf
      exact hf.1
    have hokChild : tenvValExpOk (.bindName arg 0 t₁ localEnv) := by
      simp only [tenvValExpOk, Nat.zero_add]
      exact ⟨by simpa using hfreeT1, hok⟩
    have heqChild : (.bindName arg 0 t₁ localEnv) =
        dbMerge (.bindName arg 0 t₁ tenvE1) (bindTvar targs.length tenvE2) := by
      rw [heqenv]
      rfl
    have hpremChild : numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧
        tenvCtorOk tenv.c ∧ tenvValOk tenv.v ∧
        tenvValExpOk (.bindName arg 0 t₁ localEnv) ∧
        targs.all (checkFreevars tvs []) = true ∧
        (.bindName arg 0 t₁ localEnv) =
          dbMerge (.bindName arg 0 t₁ tenvE1) (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs (.bindName arg 0 t₁ tenvE1))) := by
      exact ⟨hnum, habbrev, hctor, hval, hokChild, htargsfree, heqChild,
        by simpa [numTvs] using htargs'⟩
    have hbody := typeE_subst_E tenv tenvE2 (.bindName arg 0 t₁ localEnv) body t₂ typed
      (.bindName arg 0 t₁ tenvE1) targs tvs targs' hpremChild
    have hloc : substLocalEnv tenvE2 targs tvs (.bindName arg 0 t₁ tenvE1) =
        .bindName arg 0 (deBruijnSubst (numTvs tenvE1) targs' t₁)
          (substLocalEnv tenvE2 targs tvs tenvE1) := by
      simp only [substLocalEnv, deBruijnSubstTenvE, dbMerge, Nat.zero_add]
      rw [← htargs']
    rw [hloc] at hbody
    have htail := ihTail tenvE1 targs tvs targs' hpremKeep
    let bindings' := bindings.map fun (x, t) =>
      (x, deBruijnSubst (numTvs tenvE1) targs' t)
    have hunique' : List.lookup name bindings' = none :=
      lookup_map_snd_none name bindings
        (fun t => deBruijnSubst (numTvs tenvE1) targs' t) unique
    have hcons := TypeFuns.cons tenv (substLocalEnv tenvE2 targs tvs tenvE1)
      name arg body funs bindings'
      (deBruijnSubst (numTvs tenvE1) targs' t₁)
      (deBruijnSubst (numTvs tenvE1) targs' t₂)
      hfree' hbody htail hunique'
    simpa [bindings', deBruijnSubst, deBruijnSubstList_eq_map] using hcons

/-- Original `type_e_subst` (`typeSysPropsScript.sml:1143`): substitution of
well-formed type arguments preserves declarative expression, expression-list
and function typing. HOL's free `tenvE2` is bound once at the theorem head and
shared by all three conjuncts. The proof's private helpers are counted by
proof-length.py: HOL's proof is 331 lines; this port is 839 lines (about 2.5x). -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_e_subst"]
theorem typeESubst (tenvE2 : TenvValExp) :
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT),
      TypeE tenv tenvE e t →
      ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk tenvE ∧
        targs.all (checkFreevars tvs []) = true ∧
        tenvE = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
        TypeE tenv (dbMerge (deBruijnSubstTenvE targs tenvE1) (bindTvar tvs tenvE2)) e
          (deBruijnSubst (numTvs tenvE1) targs' t)) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (es : List AstHOL.Exp)
        (ts : List SemanticT),
      TypeEs tenv tenvE es ts →
      ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk tenvE ∧
        targs.all (checkFreevars tvs []) = true ∧
        tenvE = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
        TypeEs tenv (dbMerge (deBruijnSubstTenvE targs tenvE1) (bindTvar tvs tenvE2)) es
          (ts.map (deBruijnSubst (numTvs tenvE1) targs'))) ∧
    ∀ (tenv : TypeEnv) (tenvE : TenvValExp)
      (funs : List (MlString × MlString × AstHOL.Exp))
      (env : List (MlString × SemanticT)),
      TypeFuns tenv tenvE funs env →
      ∀ (tenvE1 : TenvValExp) (targs : List SemanticT) (tvs : Nat)
        (targs' : List SemanticT),
        numTvs tenvE2 = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧ tenvValExpOk tenvE ∧
        targs.all (checkFreevars tvs []) = true ∧
        tenvE = dbMerge tenvE1 (bindTvar targs.length tenvE2) ∧
        targs' = targs.map (deBruijnInc 0 (numTvs tenvE1)) →
        TypeFuns tenv (dbMerge (deBruijnSubstTenvE targs tenvE1) (bindTvar tvs tenvE2)) funs
          (env.map fun (x, t) =>
            (x, deBruijnSubst (numTvs tenvE1) targs' t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tenv tenvE e t h tenvE1 targs tvs targs' hprem
    exact typeE_subst_E tenv tenvE2 tenvE e t h tenvE1 targs tvs targs' hprem
  · intro tenv tenvE es ts h tenvE1 targs tvs targs' hprem
    exact typeE_subst_Es tenv tenvE2 tenvE es ts h tenvE1 targs tvs targs' hprem
  · intro tenv tenvE funs env h tenvE1 targs tvs targs' hprem
    exact typeE_subst_Funs tenv tenvE2 tenvE funs env h tenvE1 targs tvs targs' hprem

/-- Original `type_e_subst_lem` (`typeSysPropsScript.sml:1632`, local): the
specialization of `type_e_subst` to a name binding under an outer type-variable
environment. HOL's free `x` and `t1` are bound after the explicit quantifiers
in first-occurrence order, and the unused `targs' : α` retains its independent
type variable as `_targs'`. Proof length: HOL's proof is 6 lines; this port is
20 lines (about 3.3x). -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_e_subst_lem"]
theorem typeESubstLem {α : Type} (tenv : TypeEnv) (tenvE : TenvValExp)
    (e : AstHOL.Exp) (t : SemanticT) (targs : List SemanticT) (tvs : Nat)
    (_targs' : α) (x : MlString) (t1 : SemanticT) :
    TypeE tenv (.bindName x 0 t1 (bindTvar targs.length tenvE)) e t ∧
      numTvs tenvE = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧ tenvValExpOk (bindTvar targs.length tenvE) ∧
      targs.all (checkFreevars tvs []) = true ∧
      checkFreevars targs.length [] t1 = true →
    TypeE tenv (.bindName x 0 (deBruijnSubst 0 targs t1) (bindTvar tvs tenvE)) e
      (deBruijnSubst 0 targs t) := by
  intro hprem
  obtain ⟨htyped, hnum, habbrev, hctor, hval, hokBind, htargsfree, hfreeT1⟩ := hprem
  have hokB : tenvValExpOk (.bindName x 0 t1 (bindTvar targs.length tenvE)) := by
    refine ⟨?_, hokBind⟩
    simpa [bindTvar_rewrites.2.1, hnum, Nat.zero_add] using hfreeT1
  have hpremSub : numTvs tenvE = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
      tenvValOk tenv.v ∧
      tenvValExpOk (.bindName x 0 t1 (bindTvar targs.length tenvE)) ∧
      targs.all (checkFreevars tvs []) = true ∧
      (.bindName x 0 t1 (bindTvar targs.length tenvE)) =
        dbMerge (.bindName x 0 t1 .empty) (bindTvar targs.length tenvE) ∧
      targs.map (deBruijnInc 0 (numTvs (.bindName x 0 t1 .empty))) =
        targs.map (deBruijnInc 0 (numTvs (.bindName x 0 t1 .empty))) :=
    ⟨hnum, habbrev, hctor, hval, hokB, htargsfree, by simp [dbMerge], rfl⟩
  have h := (typeESubst tenvE).1 tenv
    (.bindName x 0 t1 (bindTvar targs.length tenvE)) e t htyped
    (.bindName x 0 t1 .empty) targs tvs
    (targs.map (deBruijnInc 0 (numTvs (.bindName x 0 t1 .empty)))) hpremSub
  simpa [substLocalEnv, deBruijnSubstTenvE, dbMerge, numTvs, deBruijnInc_zero.2]
    using h

end Flapjack.TypeSysProps
