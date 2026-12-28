module

public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.TypeSysProps.SubstInc
public import Flapjack.TypeSysProps.Freevars
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.DbSubst
public import Flapjack.TypeSystemHOL.Patterns

@[expose] public section

/-!
# Pattern typing under de Bruijn substitution

Counterpart of `cakeml/semantics/proofs/typeSysPropsScript.sml`'s
`type_p_subst`: substituting well-formed type arguments preserves pattern
typing for patterns and pattern lists.
-/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.AstHOL Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSoundInvariants

private theorem typeP_subst_P (n : Nat) (tenv : TypeEnv) (p : Pat) (t : SemanticT)
    (bindings : List (MlString × SemanticT)) (h : TypeP n tenv p t bindings) :
    ∀ (targs' : List SemanticT) (inc : Nat) (tvs : Nat) (targs : List SemanticT),
      tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
      targs.all (checkFreevars tvs []) = true ∧
      targs' = targs.map (deBruijnInc 0 inc) →
      TypeP (inc + tvs) tenv p (deBruijnSubst inc targs' t)
        (bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t)) := by
  refine @TypeP.rec n tenv
    (fun p t bindings _ => ∀ (targs' : List SemanticT) (inc : Nat) (tvs : Nat)
        (targs : List SemanticT),
      tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
      targs.all (checkFreevars tvs []) = true ∧
      targs' = targs.map (deBruijnInc 0 inc) →
      TypeP (inc + tvs) tenv p (deBruijnSubst inc targs' t)
        (bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t)))
    (fun ps ts bindings _ => ∀ (targs' : List SemanticT) (inc : Nat)
        (targs : List SemanticT) (tvs : Nat),
      tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
      targs.all (checkFreevars tvs []) = true ∧
      targs' = targs.map (deBruijnInc 0 inc) →
      TypePs (inc + tvs) tenv ps (ts.map (deBruijnSubst inc targs'))
        (bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p t bindings h
  case refine_1 =>
    intro t free targs' inc tvs targs hprem
    obtain ⟨_, _, hlen, htargsfree, htargs'⟩ := hprem
    rw [htargs']
    exact TypeP.any (inc + tvs) tenv (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
      (checkFreevarsLem n [] t free targs inc tvs ⟨hlen, htargsfree⟩)
  case refine_2 =>
    intro name t free targs' inc tvs targs hprem
    obtain ⟨_, _, hlen, htargsfree, htargs'⟩ := hprem
    rw [htargs']
    have hfree' := checkFreevarsLem n [] t free targs inc tvs ⟨hlen, htargsfree⟩
    exact TypeP.var (inc + tvs) tenv name
      (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t) hfree'
  case refine_3 =>
    intro n' targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.intLit (inc + tvs) tenv n'
  case refine_4 =>
    intro c targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.charLit (inc + tvs) tenv c
  case refine_5 =>
    intro s targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.stringLit (inc + tvs) tenv s
  case refine_6 =>
    intro w targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.word8Lit (inc + tvs) tenv w
  case refine_7 =>
    intro w targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.word64Lit (inc + tvs) tenv w
  case refine_8 =>
    intro name ps types params id args bindings free arity typed lookup ih
      targs' inc tvs targs hprem
    have hih := ih targs' inc targs tvs hprem
    obtain ⟨_, hctor, hlen, htargsfree, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    have hfree' : (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)))).all
        (checkFreevars (inc + tvs) []) = true := by
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact checkFreevarsLem n [] a (List.all_eq_true.mp free a ha) targs inc tvs
        ⟨hlen, htargsfree⟩
    have hlenArgs :
        (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)))).length =
        params.length := by
      rw [List.length_map]
      exact arity
    have lookupClassical :
        @nsLookup _ _ _ (Classical.typeDecidableEq MlString)
            (Classical.typeDecidableEq MlString) tenv.c name =
          some (params, types, id) := by
      have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
        instDecidableEqMlString (Classical.typeDecidableEq MlString)
        instDecidableEqMlString (Classical.typeDecidableEq MlString) tenv.c name
      rw [← irrel]
      exact lookup
    have hctorList := tenvCtorOk_lookup tenv.c name params types id
      ⟨hctor, lookupClassical⟩
    have hmap := typeSubst_deBruijnSubst_list (α := Unit) (β := Unit) () params ()
      args (targs.map (deBruijnInc 0 inc)) types inc ⟨arity.symm, hctorList⟩
    have hmap' : (types.map (typeSubst (typeSubstMap (params.zip args)))).map
          (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))) =
        types.map (typeSubst (typeSubstMap
          (params.zip (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))))) := by
      simpa [alistToFmap_eq_typeSubstMap] using hmap
    rw [hmap'] at hih
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using
      (TypeP.constructor (inc + tvs) tenv name ps types params id
        (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hfree' hlenArgs hih lookup)
  case refine_9 =>
    intro ps types bindings typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc targs tvs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using
      (TypeP.tuple (inc + tvs) tenv ps
        (types.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hih)
  case refine_10 =>
    intro p t bindings typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc tvs targs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    simpa [deBruijnSubst, deBruijnSubstList] using
      (TypeP.reference (inc + tvs) tenv p
        (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hih)
  case refine_11 =>
    intro p name t bindings typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc tvs targs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    simpa [List.map_append] using
      (TypeP.asPattern (inc + tvs) tenv p name
        (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hih)
  case refine_12 =>
    intro p t bindings free names typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc tvs targs hprem
    obtain ⟨habbrev, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    have htypeFree0 := checkFreevarsTypeNameSubst [] t 0 tenv.t ⟨habbrev, names, free⟩
    have htypeFreeInc := checkFreevarsAdd 0 [] (typeNameSubst tenv.t t) htypeFree0 inc
      (Nat.zero_le inc)
    have hsubstId := nil_deBruijnSubst inc (targs.map (deBruijnInc 0 inc))
      (typeNameSubst tenv.t t) htypeFreeInc
    rw [hsubstId] at hih ⊢
    exact TypeP.annotation (inc + tvs) tenv p t
      (bindings.map fun (x, t) =>
        (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
      free names hih
  case refine_13 =>
    intro targs' inc targs tvs hprem
    exact TypePs.nil (inc + tvs) tenv
  case refine_14 =>
    intro p ps t ts bindings rest head tail ihHead ihTail
      targs' inc targs tvs hprem
    have hihHead := ihHead targs' inc tvs targs hprem
    have hihTail := ihTail targs' inc targs tvs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hihHead hihTail ⊢
    simpa [List.map_append] using
      (TypePs.cons (inc + tvs) tenv p ps
        (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
        (ts.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        (rest.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hihHead hihTail)

private theorem typePs_subst_P (n : Nat) (tenv : TypeEnv) (ps : List Pat)
    (ts : List SemanticT) (bindings : List (MlString × SemanticT))
    (h : TypePs n tenv ps ts bindings) :
    ∀ (targs' : List SemanticT) (inc : Nat) (targs : List SemanticT) (tvs : Nat),
      tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
      targs.all (checkFreevars tvs []) = true ∧
      targs' = targs.map (deBruijnInc 0 inc) →
      TypePs (inc + tvs) tenv ps (ts.map (deBruijnSubst inc targs'))
        (bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t)) := by
  refine @TypePs.rec n tenv
    (fun p t bindings _ => ∀ (targs' : List SemanticT) (inc : Nat) (tvs : Nat)
        (targs : List SemanticT),
      tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
      targs.all (checkFreevars tvs []) = true ∧
      targs' = targs.map (deBruijnInc 0 inc) →
      TypeP (inc + tvs) tenv p (deBruijnSubst inc targs' t)
        (bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t)))
    (fun ps ts bindings _ => ∀ (targs' : List SemanticT) (inc : Nat)
        (targs : List SemanticT) (tvs : Nat),
      tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
      targs.all (checkFreevars tvs []) = true ∧
      targs' = targs.map (deBruijnInc 0 inc) →
      TypePs (inc + tvs) tenv ps (ts.map (deBruijnSubst inc targs'))
        (bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ps ts bindings h
  case refine_1 =>
    intro t free targs' inc tvs targs hprem
    obtain ⟨_, _, hlen, htargsfree, htargs'⟩ := hprem
    rw [htargs']
    exact TypeP.any (inc + tvs) tenv (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
      (checkFreevarsLem n [] t free targs inc tvs ⟨hlen, htargsfree⟩)
  case refine_2 =>
    intro name t free targs' inc tvs targs hprem
    obtain ⟨_, _, hlen, htargsfree, htargs'⟩ := hprem
    rw [htargs']
    have hfree' := checkFreevarsLem n [] t free targs inc tvs ⟨hlen, htargsfree⟩
    exact TypeP.var (inc + tvs) tenv name
      (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t) hfree'
  case refine_3 =>
    intro n' targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.intLit (inc + tvs) tenv n'
  case refine_4 =>
    intro c targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.charLit (inc + tvs) tenv c
  case refine_5 =>
    intro s targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.stringLit (inc + tvs) tenv s
  case refine_6 =>
    intro w targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.word8Lit (inc + tvs) tenv w
  case refine_7 =>
    intro w targs' inc tvs targs _hprem
    simpa [deBruijnSubst, deBruijnSubstList] using TypeP.word64Lit (inc + tvs) tenv w
  case refine_8 =>
    intro name ps types params id args bindings free arity typed lookup ih
      targs' inc tvs targs hprem
    have hih := ih targs' inc targs tvs hprem
    obtain ⟨_, hctor, hlen, htargsfree, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    have hfree' : (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)))).all
        (checkFreevars (inc + tvs) []) = true := by
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact checkFreevarsLem n [] a (List.all_eq_true.mp free a ha) targs inc tvs
        ⟨hlen, htargsfree⟩
    have hlenArgs :
        (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)))).length =
        params.length := by
      rw [List.length_map]
      exact arity
    have lookupClassical :
        @nsLookup _ _ _ (Classical.typeDecidableEq MlString)
            (Classical.typeDecidableEq MlString) tenv.c name =
          some (params, types, id) := by
      have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
        instDecidableEqMlString (Classical.typeDecidableEq MlString)
        instDecidableEqMlString (Classical.typeDecidableEq MlString) tenv.c name
      rw [← irrel]
      exact lookup
    have hctorList := tenvCtorOk_lookup tenv.c name params types id
      ⟨hctor, lookupClassical⟩
    have hmap := typeSubst_deBruijnSubst_list (α := Unit) (β := Unit) () params ()
      args (targs.map (deBruijnInc 0 inc)) types inc ⟨arity.symm, hctorList⟩
    have hmap' : (types.map (typeSubst (typeSubstMap (params.zip args)))).map
          (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))) =
        types.map (typeSubst (typeSubstMap
          (params.zip (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))))) := by
      simpa [alistToFmap_eq_typeSubstMap] using hmap
    rw [hmap'] at hih
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using
      (TypeP.constructor (inc + tvs) tenv name ps types params id
        (args.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hfree' hlenArgs hih lookup)
  case refine_9 =>
    intro ps types bindings typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc targs tvs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using
      (TypeP.tuple (inc + tvs) tenv ps
        (types.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hih)
  case refine_10 =>
    intro p t bindings typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc tvs targs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    simpa [deBruijnSubst, deBruijnSubstList] using
      (TypeP.reference (inc + tvs) tenv p
        (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hih)
  case refine_11 =>
    intro p name t bindings typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc tvs targs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    simpa [List.map_append] using
      (TypeP.asPattern (inc + tvs) tenv p name
        (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hih)
  case refine_12 =>
    intro p t bindings free names typed ih targs' inc tvs targs hprem
    have hih := ih targs' inc tvs targs hprem
    obtain ⟨habbrev, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hih ⊢
    have htypeFree0 := checkFreevarsTypeNameSubst [] t 0 tenv.t ⟨habbrev, names, free⟩
    have htypeFreeInc := checkFreevarsAdd 0 [] (typeNameSubst tenv.t t) htypeFree0 inc
      (Nat.zero_le inc)
    have hsubstId := nil_deBruijnSubst inc (targs.map (deBruijnInc 0 inc))
      (typeNameSubst tenv.t t) htypeFreeInc
    rw [hsubstId] at hih ⊢
    exact TypeP.annotation (inc + tvs) tenv p t
      (bindings.map fun (x, t) =>
        (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
      free names hih
  case refine_13 =>
    intro targs' inc targs tvs hprem
    exact TypePs.nil (inc + tvs) tenv
  case refine_14 =>
    intro p ps t ts bindings rest head tail ihHead ihTail
      targs' inc targs tvs hprem
    have hihHead := ihHead targs' inc tvs targs hprem
    have hihTail := ihTail targs' inc targs tvs hprem
    obtain ⟨_, _, _, _, htargs'⟩ := hprem
    rw [htargs'] at hihHead hihTail ⊢
    simpa [List.map_append] using
      (TypePs.cons (inc + tvs) tenv p ps
        (deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t)
        (ts.map (deBruijnSubst inc (targs.map (deBruijnInc 0 inc))))
        (bindings.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        (rest.map fun (x, t) =>
          (x, deBruijnSubst inc (targs.map (deBruijnInc 0 inc)) t))
        hihHead hihTail)

/-- Original `type_p_subst` (`typeSysPropsScript.sml:952`): substituting
well-formed type arguments preserves pattern and pattern-list typing. The
premise with the environment checks and the substitution-list equations is
HOL's single conjunction, kept as one hypothesis per conjunct; the binder order
of each conjunct is preserved (`targs' inc tvs targs` for `TypeP`,
`targs' inc targs tvs` for `TypePs`). HOL's proof is 20 lines; this port is 313
lines (5 own plus 308 private-helper lines, about 15.7x) because the mutual
`TypeP`/`TypePs` recursion is duplicated with explicit recursor cases. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_p_subst"]
theorem type_p_subst :
    (∀ (n : Nat) (tenv : TypeEnv) (p : Pat) (t : SemanticT)
        (new_bindings : List (MlString × SemanticT)),
      TypeP n tenv p t new_bindings →
        ∀ (targs' : List SemanticT) (inc : Nat) (tvs : Nat) (targs : List SemanticT),
          tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
            targs.all (checkFreevars tvs []) = true ∧
            targs' = targs.map (deBruijnInc 0 inc) →
          TypeP (inc + tvs) tenv p (deBruijnSubst inc targs' t)
            (new_bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t))) ∧
    (∀ (n : Nat) (tenv : TypeEnv) (ps : List Pat) (ts : List SemanticT)
        (new_bindings : List (MlString × SemanticT)),
      TypePs n tenv ps ts new_bindings →
        ∀ (targs' : List SemanticT) (inc : Nat) (targs : List SemanticT) (tvs : Nat),
          tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧ n = inc + targs.length ∧
            targs.all (checkFreevars tvs []) = true ∧
            targs' = targs.map (deBruijnInc 0 inc) →
          TypePs (inc + tvs) tenv ps (ts.map (deBruijnSubst inc targs'))
            (new_bindings.map fun (x, t) => (x, deBruijnSubst inc targs' t))) := by
  constructor
  · intro n tenv p t bindings h
    exact typeP_subst_P n tenv p t bindings h
  · intro n tenv ps ts bindings h
    exact typePs_subst_P n tenv ps ts bindings h

end Flapjack.TypeSysProps
