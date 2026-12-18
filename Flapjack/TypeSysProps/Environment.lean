module

public import Flapjack.TypeSoundInvariants
public import Flapjack.TypeSystemHOL.Declarations
public import Flapjack.NamespaceProps
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.InstanceIrrelevance
public import Flapjack.TypeSysProps.Freevars

@[expose] public section

/-! Well-formed declarative environments are closed under extension. -/
namespace Flapjack.TypeSysProps

noncomputable local instance (α : Type) : DecidableEq α := Classical.typeDecidableEq α

open Flapjack.NamespaceHOL Flapjack.TypeSystemHOL Flapjack.TypeSoundInvariants
  Flapjack.Basis.Pure.MlString Flapjack.AstHOL

/-- Binding names does not change the number of local type variables. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "num_tvs_bind_var_list"]
theorem numTvsBindVarList (tvs : Nat) (bindings : List (MlString × SemanticT)) (env : TenvValExp) :
    numTvs (bindVarList tvs bindings env) = numTvs env := by
  induction bindings with
  | nil => simp [bindVarList]
  | cons entry rest ih =>
    rcases entry with ⟨name, ty⟩
    simp [bindVarList, numTvs, ih]

/-- Well-typed function bindings preserve the local value-environment
invariant when they are added at de Bruijn level zero. The unused polymorphic
binder is present in the HOL theorem and is retained here. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_val_exp_ok_bvl_funs"]
theorem tenvValExpOkBvlFuns {α : Type} (funs : List (MlString × MlString × Flapjack.AstHOL.Exp))
    (output : List (MlString × SemanticT)) (env : TypeEnv)
    (bindings : List (MlString × SemanticT)) (_tenvVal : α) (localEnv : TenvValExp) :
    TypeFuns env (bindVarList 0 bindings localEnv) funs output ∧ tenvValExpOk localEnv →
      tenvValExpOk (bindVarList 0 output localEnv) := by
  intro ⟨typed, ok⟩
  induction funs generalizing output with
  | nil =>
    cases typed
    simpa [bindVarList] using ok
  | cons first rest ih =>
    cases typed with
    | cons envE name arg body funs binds t1 t2 free typed tail unique =>
      simp only [bindVarList, tenvValExpOk, numTvsBindVarList, Nat.zero_add]
      refine ⟨?_, ih _ tail⟩
      simpa [numTvsBindVarList] using free

/-- Well-typed function bindings preserve the local value-environment invariant
when they are added at the given de Bruijn level. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_val_exp_ok_bvl_tvs"]
theorem tenvValExpOkBvlTvs (funs : List (MlString × MlString × Flapjack.AstHOL.Exp))
    (env : TypeEnv) (output : List (MlString × SemanticT)) (tvs : Nat)
    (bindings : List (MlString × SemanticT)) (localEnv : TenvValExp) :
    TypeFuns env (bindVarList 0 bindings (bindTvar tvs localEnv)) funs output ∧
      tenvValExpOk localEnv →
      tenvValExpOk (bindVarList tvs output localEnv) := by
  intro ⟨typed, ok⟩
  induction funs generalizing output with
  | nil =>
    cases typed
    simpa [bindVarList] using ok
  | cons first rest ih =>
    cases typed with
    | cons envE name arg body funs binds t1 t2 free typed tail unique =>
      have hnum : numTvs (bindVarList 0 bindings (bindTvar tvs localEnv)) =
          tvs + numTvs localEnv := by
        rw [numTvsBindVarList]
        cases tvs with
        | zero => simp [bindTvar]
        | succ n => simp [bindTvar, numTvs]
      simp only [bindVarList, tenvValExpOk]
      refine ⟨?_, ih binds tail⟩
      rw [numTvsBindVarList]
      rw [hnum] at free
      exact free

/-- Function typing over a closed local environment yields a well-formed value
environment. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_funs_tenv_exp_ok"]
theorem typeFunsTenvExpOk (funs : List (MlString × MlString × Flapjack.AstHOL.Exp))
    (output : List (MlString × SemanticT)) (env : TypeEnv) (localEnv : TenvValExp)
    (tvs : Nat) (bindings : List (MlString × SemanticT)) :
    numTvs localEnv = 0 ∧
      TypeFuns env (bindVarList 0 bindings (bindTvar tvs localEnv)) funs output →
      tenvValExpOk (bindVarList tvs output TenvValExp.empty) := by
  intro ⟨hzero, typed⟩
  induction funs generalizing output with
  | nil =>
    cases typed
    simp [bindVarList, tenvValExpOk]
  | cons first rest ih =>
    cases typed with
    | cons envE name arg body funs binds t1 t2 free typed tail unique =>
      have hnum : numTvs (bindVarList 0 bindings (bindTvar tvs localEnv)) = tvs := by
        rw [numTvsBindVarList]
        cases tvs with
        | zero => simp [bindTvar, hzero]
        | succ n => simp [bindTvar, numTvs, hzero]
      simp only [bindVarList, tenvValExpOk]
      refine ⟨?_, ih binds tail⟩
      rw [numTvsBindVarList]
      simp only [numTvs, Nat.add_zero]
      rw [hnum] at free
      exact free

/-- Adding well-formed monomorphic bindings preserves the local environment
invariant. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_val_exp_ok_bvl"]
theorem tenvValExpOkBvl (localEnv : TenvValExp) (bindings : List (MlString × SemanticT)) :
    tenvValExpOk localEnv ∧ (bindings.map Prod.snd).all (checkFreevars (numTvs localEnv) []) = true →
      tenvValExpOk (bindVarList 0 bindings localEnv) := by
  intro ⟨ok, checks⟩
  induction bindings with
  | nil => simpa [bindVarList] using ok
  | cons entry rest ih =>
    rcases entry with ⟨name, ty⟩
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at checks
    simp only [bindVarList, tenvValExpOk, numTvsBindVarList, Nat.zero_add]
    exact ⟨checks.1, ih checks.2⟩

/-- Instantiating a value found in a well-formed local environment preserves
the free-variable bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tveLookup_freevars_subst"]
theorem tveLookupFreevarsSubst (localEnv : TenvValExp) (args : List SemanticT) (name : MlString)
    (t : SemanticT) (inc : Nat) :
    args.all (checkFreevars (inc + numTvs localEnv) []) = true ∧
    tveLookup name inc localEnv = some (args.length, t) ∧ tenvValExpOk localEnv →
      checkFreevars (inc + numTvs localEnv) [] (deBruijnSubst 0 args t) = true := by
  induction localEnv generalizing inc t with
  | empty => simp [tveLookup]
  | bindTvar tvs rest ih =>
    intro ⟨all, found, ok⟩
    simp only [numTvs, tveLookup, tenvValExpOk] at all found ok ⊢
    simpa [Nat.add_assoc] using ih t (inc + tvs) ⟨by simpa [Nat.add_assoc] using all, found, ok⟩
  | bindName boundName tvs ty rest ih =>
    intro ⟨all, found, ok⟩
    simp only [numTvs, tveLookup, tenvValExpOk] at all found ok ⊢
    by_cases same : boundName = name
    · simp [same] at found
      obtain ⟨rfl, rfl⟩ := found
      apply checkFreevarsSubstInc _ [] ty ok.1 (numTvs rest) args inc
      exact ⟨rfl, all⟩
    · simp [same] at found
      exact ih t inc ⟨all, found, ok.2⟩

@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "extend_dec_tenv_ok"]
theorem extendDecTenvOk (tenv tenv' : TypeEnv)
    (h : tenvOk tenv ∧ tenvOk tenv') : tenvOk (extendDecTenv tenv tenv') := by
  refine ⟨?_, ?_, ?_⟩
  · exact nsAll_nsAppend _ _ _ ⟨h.1.1, h.2.1⟩
  · exact nsAll_nsAppend _ _ _ ⟨h.1.2.1, h.2.2.1⟩
  · exact nsAll_nsAppend _ _ _ ⟨h.1.2.2, h.2.2.2⟩

/-- Appending an empty-namespace extension of a local environment is the same
as extending the target namespace directly. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "add_tenvE_nsAppend"]
theorem addTenvE_nsAppend {M : Type} (localEnv : TenvValExp)
    (env : Namespace M MlString (Nat × SemanticT)) :
    nsAppend (addTenvE localEnv nsEmpty) env = addTenvE localEnv env := by
  have appendBind : ∀ {M : Type} (name : MlString) (value : Nat × SemanticT)
      (rest other : Namespace M MlString (Nat × SemanticT)),
      nsAppend (nsBind name value rest) other = nsBind name value (nsAppend rest other) := by
    intro M name value rest other
    cases rest with
    | bind vs ms =>
      cases other with
      | bind vs' ms' => simp [nsBind, nsAppend]
  induction localEnv with
  | empty =>
    cases env with
    | bind vs ms => simp [addTenvE, nsAppend, nsEmpty]
  | bindTvar _ rest ih =>
    simp only [addTenvE]
    exact ih
  | bindName name tvs t rest ih =>
    simp only [addTenvE]
    rw [appendBind name (tvs, t), ih]

/-- The empty declaration list types exactly the empty type-id set and the
empty environment. -/
@[simp, hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_ds_empty"]
theorem typeDsEmpty (extra : Bool) (tenv : TypeEnv) (ids : TypeIds) (r : TypeEnv) :
    TypeDs extra tenv [] ids r ↔ ids = (fun _ => False) ∧ r = ⟨nsEmpty, nsEmpty, nsEmpty⟩ := by
  constructor
  · intro typed
    cases typed
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact TypeDs.nil extra tenv

/-- Extending a declaration environment is associative. -/
@[simp, hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "extend_dec_tenv_assoc"]
theorem extendDecTenv_assoc (tenv1 tenv2 tenv3 : TypeEnv) :
    extendDecTenv tenv1 (extendDecTenv tenv2 tenv3) =
      extendDecTenv (extendDecTenv tenv1 tenv2) tenv3 := by
  simp [extendDecTenv, nsAppend_assoc]

/-- Appending two abbreviation environments preserves well-formedness. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_abbrev_ok_merge"]
theorem tenvAbbrevOk_merge {M N : Type} (env1 env2 : Namespace M N (List MlString × SemanticT)) :
    tenvAbbrevOk env1 ∧ tenvAbbrevOk env2 → tenvAbbrevOk (nsAppend env1 env2) := by
  intro h
  exact nsAll_nsAppend _ _ _ h

/-- Appending two constructor environments preserves well-formedness. -/
@[simp, hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_ctor_ok_merge"]
theorem tenvCtorOk_merge {M N Tag : Type}
    (env1 env2 : Namespace M N (List MlString × List SemanticT × Tag)) :
    tenvCtorOk env1 ∧ tenvCtorOk env2 → tenvCtorOk (nsAppend env1 env2) := by
  intro h
  exact nsAll_nsAppend _ _ _ h

/-- A short lookup found by the local environment survives adding local
bindings, provided its type satisfies the local bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "nsLookup_add_tenvE1"]
theorem nsLookup_addTenvE1 {M : Type} [DecidableEq M] (localEnv : TenvValExp)
    (env : Namespace M MlString (Nat × SemanticT)) (n : MlString) (tvs : Nat)
    (t : SemanticT) (tvs2 : Nat) :
    checkFreevars tvs2 [] t = true ∧ tveLookup n tvs localEnv = some (tvs2, t) →
      nsLookup (addTenvE localEnv env) (.short n) = some (tvs2, t) := by
  intro h
  induction localEnv generalizing tvs with
  | empty => cases h.2
  | bindTvar bound rest ih =>
    simp only [tveLookup] at h
    simp only [addTenvE]
    exact ih _ h
  | bindName name bound ty rest ih =>
    by_cases same : name = n
    · rw [← same] at h ⊢
      simp only [tveLookup] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h.2
      simp only [addTenvE]
      rw [nsLookup_nsBind.1 name (tvs2, ty) (addTenvE rest env)]
      rw [nil_deBruijnInc tvs2 tvs ty (Or.inr h.1)]
    · simp only [tveLookup] at h
      have restFound := ih _ ⟨h.1, by simpa [same] using h.2⟩
      have different : (Ident.short n : Ident M MlString) ≠ Ident.short name := by
        intro h
        exact same (by simpa using h.symm)
      simp only [addTenvE]
      rw [nsLookup_nsBind.2 (Ident.short n) name (bound, ty) (addTenvE rest env) different]
      exact restFound

/-- A short lookup missed by the local environment survives adding local
bindings. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "nsLookup_add_tenvE2"]
theorem nsLookup_addTenvE2 {M : Type} [DecidableEq M] (localEnv : TenvValExp)
    (env : Namespace M MlString (Nat × SemanticT)) (n : MlString) (tvs : Nat)
    (t : SemanticT) (tvs2 : Nat) :
    tveLookup n tvs localEnv = none ∧ nsLookup env (.short n) = some (tvs2, t) →
      nsLookup (addTenvE localEnv env) (.short n) = some (tvs2, t) := by
  intro h
  induction localEnv generalizing tvs with
  | empty => exact h.2
  | bindTvar bound rest ih =>
    simp only [tveLookup] at h
    simp only [addTenvE]
    exact ih _ h
  | bindName name bound ty rest ih =>
    by_cases same : name = n
    · rw [← same] at h ⊢
      simp only [tveLookup] at h
      simp at h
    · simp only [tveLookup] at h
      have restFound := ih _ ⟨by simpa [same] using h.1, h.2⟩
      have different : (Ident.short n : Ident M MlString) ≠ Ident.short name := by
        intro h
        exact same (by simpa using h.symm)
      simp only [addTenvE]
      rw [nsLookup_nsBind.2 (Ident.short n) name (bound, ty) (addTenvE rest env) different]
      exact restFound

/-- A qualified lookup found in the environment survives adding local bindings. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "nsLookup_add_tenvE3"]
theorem nsLookup_addTenvE3 {M : Type} [DecidableEq M] (localEnv : TenvValExp)
    (env : Namespace M MlString (Nat × SemanticT)) (n : Ident M MlString) (t : SemanticT)
    (tvs2 : Nat) (mn : M) :
    nsLookup env (.long mn n) = some (tvs2, t) →
      nsLookup (addTenvE localEnv env) (.long mn n) = some (tvs2, t) := by
  intro found
  induction localEnv with
  | empty => exact found
  | bindTvar bound rest ih =>
    simp only [addTenvE]
    exact ih
  | bindName name bound ty rest ih =>
    have different : (Ident.long mn n : Ident M MlString) ≠ Ident.short name := by
      intro h
      cases h
    simp only [addTenvE]
    rw [nsLookup_nsBind.2 (Ident.long mn n) name (bound, ty) (addTenvE rest env) different]
    exact ih

/-- A constructor-environment lookup satisfies the source free-variable check. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_ctor_ok_lookup"]
theorem tenvCtorOk_lookup {M N Tag : Type}
    (env : Namespace M N (List MlString × List SemanticT × Tag)) (cn : Ident M N)
    (tvs : List MlString) (ts : List SemanticT) (tn : Tag) :
    tenvCtorOk env ∧ nsLookup env cn = some (tvs, ts, tn) →
      ts.all (checkFreevars 0 tvs) = true := by
  intro h
  exact List.all_eq_true.mpr (nsLookup_nsAll env cn
    (fun _ entry => ∀ t ∈ entry.2.1, checkFreevars 0 entry.1 t = true) (tvs, ts, tn) h)

/-- Adding a zero-count local environment preserves the source value-environment
well-formedness. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "tenv_val_ok_add_tenvE"]
theorem tenvValOk_addTenvE (localEnv : TenvValExp) {M : Type}
    (env : Namespace M MlString (Nat × SemanticT)) :
    numTvs localEnv = 0 ∧ tenvValExpOk localEnv ∧ tenvValOk env →
      tenvValOk (addTenvE localEnv env) := by
  intro h
  induction localEnv with
  | empty => exact h.2.2
  | bindTvar bound rest ih =>
    simp only [numTvs, tenvValExpOk, addTenvE] at h ⊢
    exact ih ⟨by omega, h.2.1, h.2.2⟩
  | bindName name bound ty rest ih =>
    simp only [numTvs, tenvValExpOk, tenvValOk, addTenvE] at h ⊢
    obtain ⟨hnum, rest1, hval⟩ := h
    obtain ⟨hfree, hok⟩ := rest1
    have freeHere : checkFreevars bound [] ty = true := by simpa [hnum] using hfree
    exact nsAll_nsBind _ name (bound, ty) (addTenvE rest env)
      ⟨freeHere, ih ⟨hnum, hok, hval⟩⟩

/-- Adding a bound variable list is the same as binding that list. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "add_tenvE_bvl"]
theorem addTenvE_bvl (n : Nat) (bindings : List (MlString × SemanticT)) (localEnv : TenvValExp)
    {M : Type} (env : Namespace M MlString (Nat × SemanticT)) :
    addTenvE (bindVarList n bindings localEnv) env =
      nsBindList (bindings.map fun (x, t) => (x, (n, t))) (addTenvE localEnv env) := by
  induction bindings with
  | nil => simp [bindVarList, nsBindList]
  | cons entry rest ih =>
    rcases entry with ⟨x, t⟩
    simp only [bindVarList, addTenvE, List.map_cons, nsBindList, List.foldr_cons, ih]

/-- A single declaration types exactly as the declaration judgment itself. -/
@[simp, hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_ds_sing"]
theorem typeDsSing (extra : Bool) (tenv : TypeEnv) (d : Dec) (ids : TypeIds) (r : TypeEnv) :
    TypeDs extra tenv [d] ids r ↔ TypeD extra tenv d ids r := by
  have unionEmpty : ∀ ids : TypeIds, unionTypeIds ids (fun _ => False) = ids := by
    intro ids
    funext n
    exact propext ⟨fun h => h.elim id False.elim, fun h => Or.inl h⟩
  have extendEmpty : ∀ env : TypeEnv, extendDecTenv ⟨nsEmpty, nsEmpty, nsEmpty⟩ env = env := by
    intro env
    simp [extendDecTenv, nsAppend_nsEmpty]
  have disjointEmpty : ∀ ids : TypeIds, disjointTypeIds ids (fun _ => False) := by
    intro ids id h hb
    exact hb
  constructor
  · intro typed
    cases typed
    rename_i env₁ env₂ ids₁ ids₂ disjoint head tail
    cases tail
    rw [unionEmpty, extendEmpty]
    exact head
  · intro typed
    have nilTail : TypeDs extra (extendDecTenv r tenv) [] (fun _ => False)
        ⟨nsEmpty, nsEmpty, nsEmpty⟩ := TypeDs.nil _ _
    have built := TypeDs.cons extra tenv d [] r ⟨nsEmpty, nsEmpty, nsEmpty⟩ ids (fun _ => False)
      typed nilTail (disjointEmpty ids)
    rw [unionEmpty, extendEmpty] at built
    exact built

/-- Original `eLookupC_weak` (`weakeningScript.sml:138`): a constructor lookup
    in the implementation environment is found unchanged in the weaker one, because
    `weak_tenv`'s constructor relation is `nsSub` with equality. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "eLookupC_weak"]
theorem eLookupC_weak (cn : Ident MlString MlString) (tenv tenv' : TypeEnv)
    (tvs : List MlString) (ts : List SemanticT) (tn : TypeIdent)
    (h : weakTenv tenv' tenv ∧ nsLookup tenv.c cn = some (tvs, ts, tn)) :
    nsLookup tenv'.c cn = some (tvs, ts, tn) := by
  obtain ⟨hweak, hlookup⟩ := h
  obtain ⟨entry, hentry, heq⟩ := hweak.2.1 cn (tvs, ts, tn) hlookup
  rw [heq]
  exact hentry

/-- Original `eLookupV_weak` (`weakeningScript.sml:148`): a variable lookup in the
    implementation environment is found in the weaker one at a related type scheme,
    because `weak_tenv`'s value relation is `nsSub` with `tscheme_inst`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "eLookupV_weak"]
theorem eLookupV_weak (n : Ident MlString MlString) (tenv tenv' : TypeEnv)
    (tvs : Nat) (t : SemanticT)
    (h : weakTenv tenv' tenv ∧ nsLookup tenv.v n = some (tvs, t)) :
    ∃ tvs' t', nsLookup tenv'.v n = some (tvs', t') ∧ tschemeInst (tvs, t) (tvs', t') := by
  obtain ⟨hweak, hlookup⟩ := h
  obtain ⟨entry, hentry, hrel⟩ := hweak.1.1 n (tvs, t) hlookup
  obtain ⟨tvs', t'⟩ := entry
  exact ⟨tvs', t', hentry, hrel⟩

/-- Substituting the identity context leaves any in-range type unchanged, so
    the de Bruijn variables below the bound all pass the free-variable check. -/
private theorem rangeVarDb_all (n : Nat) :
    ((List.range n).map SemanticT.varDb).all (checkFreevars n []) = true := by
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have hlt : i < n := List.mem_range.mp hi
  simp [checkFreevars, hlt]

/-- Original `weak_tenv_refl` (`weakeningScript.sml:39`): a well-formed value
    environment weakens itself. HOL's `nsSub_refl` takes the reflexive value
    relation `check_freevars` and the vacuous constructor relation `T`; Lean
    unfolds `weakTenv`'s `nsSub` directly. `tenvValOk` was elaborated under
    `TypeSoundInvariants`'s classical instance while `weakTenv`'s `nsSub` uses
    the global `instDecidableEqMlString`, so the lookup hypothesis is moved
    across with `nsLookup_decEq_irrel`; HOL has a single equality and needs no
    such step. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weak_tenv_refl"]
theorem weakTenv_refl (tenv : TypeEnv) (hok : tenvValOk tenv.v) : weakTenv tenv tenv := by
  simp only [weakTenv, tenvValOk, nsSub, nsAll] at hok ⊢
  constructor
  · constructor
    · intro id v1 found
      have irrel := nsLookup_decEq_irrel instDecidableEqMlString
        (Classical.typeDecidableEq MlString) instDecidableEqMlString
        (Classical.typeDecidableEq MlString) tenv.v id
      have foundSpec := found
      rw [irrel] at foundSpec
      have hfree : checkFreevars v1.1 [] v1.2 = true := hok id v1 foundSpec
      refine ⟨v1, found, ?_⟩
      refine ⟨(List.range v1.1).map SemanticT.varDb, by simp, hfree, ?_, ?_⟩
      · exact rangeVarDb_all v1.1
      · exact deBruijnSubst_id.1 v1.2 v1.1 hfree
    · intro path absent
      exact absent
  · constructor
    · intro id v1 found
      exact ⟨v1, found, rfl⟩
    · intro path absent
      exact absent

end Flapjack.TypeSysProps
