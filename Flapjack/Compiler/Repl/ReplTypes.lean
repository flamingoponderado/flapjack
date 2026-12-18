module

public import Flapjack.TypeSoundInvariants
public import Flapjack.PrimTypesHOL.Types
public import Flapjack.Compiler.Inference.EnvRel
public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Flapjack.TypeSysProps.TypingLists

@[expose] public section

/-! Primitive type-environment facts used by the compiler and REPL proofs. -/
namespace Flapjack.Compiler.Repl.ReplTypes
open Flapjack.NamespaceHOL Flapjack.PrimTypesHOL Flapjack.TypeSystemHOL Flapjack.TypeSoundInvariants

/-- HOL's `simple_type`: the three reference types the REPL tracks. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "simple_type"]
inductive SimpleType where
  | bool | str | exn
  deriving DecidableEq, Repr

/-- Original `to_type_def`: the inference-type rendering of a reference type. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "to_type_def"]
def toType : SimpleType → Flapjack.Compiler.Inference.InferT
  | .bool => .app [] TboolNum
  | .str => .app [] TstringNum
  | .exn => .app [] TexnNum

/-- Original `to_type_TS_def`: the declarative-type rendering. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "to_type_TS_def"]
def toTypeTS : SimpleType → SemanticT
  | .bool => .app [] TboolNum
  | .str => .app [] TstringNum
  | .exn => .app [] TexnNum

/-- Original `roll_back_def`: keep the old environment and the new identifier. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "roll_back_def"]
def rollBack : Flapjack.Compiler.Inference.Infer.Env × Nat →
    Flapjack.Compiler.Inference.Infer.Env × Nat →
      Flapjack.Compiler.Inference.Infer.Env × Nat
  | (oldIenv, _), (_, newNextId) => (oldIenv, newNextId)

/-- Original `FST_roll_back`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "FST_roll_back"]
theorem fst_rollBack (x y : Flapjack.Compiler.Inference.Infer.Env × Nat) :
    (rollBack x y).1 = x.1 := by
  obtain ⟨oldIenv, oldNextId⟩ := x
  obtain ⟨newIenv, newNextId⟩ := y
  rfl

/-- Original `SND_roll_back`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "SND_roll_back"]
theorem snd_rollBack (x y : Flapjack.Compiler.Inference.Infer.Env × Nat) :
    (rollBack x y).2 = y.2 := by
  obtain ⟨oldIenv, oldNextId⟩ := x
  obtain ⟨newIenv, newNextId⟩ := y
  rfl

/-- Original `convert_t_to_type`: both renderings agree through `convert_t`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "convert_t_to_type"]
theorem convertT_toType (t : SimpleType) :
    Flapjack.Compiler.Inference.EnvRel.convertT (toType t) = toTypeTS t := by
  cases t
  · simp [toType, toTypeTS, Flapjack.Compiler.Inference.EnvRel.convertTEqn]
  · simp [toType, toTypeTS, Flapjack.Compiler.Inference.EnvRel.convertTEqn]
  · simp [toType, toTypeTS, Flapjack.Compiler.Inference.EnvRel.convertTEqn]

@[hol "cakeml/compiler/repl/repl_typesScript.sml" "init_config_tenv_to_ienv"]
theorem initConfig_eq_tenvToIenv :
    Flapjack.Compiler.Inference.Infer.initConfig =
      Flapjack.Compiler.Inference.EnvRel.tenvToIenv primTenv := by
  simp [Flapjack.Compiler.Inference.Infer.initConfig,
    Flapjack.Compiler.Inference.EnvRel.tenvToIenv, primTenv, nsEmpty, nsMap]

@[hol "cakeml/compiler/repl/repl_typesScript.sml" "tenv_ok_prim_tenv"]
theorem tenvOkPrimTenv : tenvOk primTenv := by
  unfold tenvOk tenvValOk tenvCtorOk tenvAbbrevOk
  simp only [nsAll, primTenv, alistToNs, nsEmpty]
  constructor
  · intro id v h
    cases id <;> simp [nsLookup] at h
  · constructor
    · intro id v h
      cases id with
      | long m id => simp [nsLookup] at h
      | short name =>
        simp only [nsLookup, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h
        simp only [List.lookup] at h
        repeat' (split at h <;> simp_all)
        all_goals subst v
        all_goals simp_all [checkFreevars, checkFreevarsList]
    · intro id v h
      cases id with
      | long m id => simp [nsLookup] at h
      | short name =>
        simp only [nsLookup, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h
        simp only [List.lookup] at h
        repeat' (split at h <;> simp_all)
        all_goals subst v
        all_goals simp_all [checkFreevars, checkFreevarsList]

/-- Original `check_ref_types_def`: the REPL accepts a reference type when the
    inference environment binds the name to `ref ty` and the value environment
    binds it to a location. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "check_ref_types_def"]
def checkRefTypes (types : Flapjack.Compiler.Inference.Infer.Env)
    (env : Flapjack.SemanticPrimitivesHOL.SemEnv Flapjack.SemanticPrimitivesHOL.Value)
    (entry : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat) : Prop :=
  nsLookup types.infV entry.1 = some (0, .app [toType entry.2.1] TrefNum) ∧
    nsLookup env.v entry.1 = some (.loc true entry.2.2)

/-- Original `check_ref_types_TS_def`: the declarative-environment analogue. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "check_ref_types_TS_def"]
def checkRefTypesTS (types : TypeEnv)
    (env : Flapjack.SemanticPrimitivesHOL.SemEnv Flapjack.SemanticPrimitivesHOL.Value)
    (entry : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat) : Prop :=
  nsLookup types.v entry.1 = some (0, .app [toTypeTS entry.2.1] TrefNum) ∧
    nsLookup env.v entry.1 = some (.loc true entry.2.2)

/-- Original `ref_lookup_ok_def`: the store holds a value of the expected
    reference type at the recorded location. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "ref_lookup_ok_def"]
def refLookupOk
    (refs : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (entry : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat) : Prop :=
  ∃ v : Flapjack.SemanticPrimitivesHOL.Value,
    Flapjack.SemanticPrimitivesHOL.storeLookup entry.2.2 refs = some (.refv v) ∧
      (entry.2.1 = .bool →
        v = Flapjack.SemanticPrimitivesHOL.boolValue true ∨
          v = Flapjack.SemanticPrimitivesHOL.boolValue false) ∧
      (entry.2.1 = .str → ∃ t : Flapjack.Basis.Pure.MlString.MlString,
        v = .litv (.strLit t)) ∧
      (entry.2.1 = .exn → ∃ s : Nat,
        ∃ ls : List Flapjack.SemanticPrimitivesHOL.Value,
          v = .conv (some (.exnStamp s)) ls)

/-- Original `ienv_to_tenv_init_config`: converting the initial inference
environment yields the primitive declarative type environment. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "ienv_to_tenv_init_config"]
theorem ienvToTenv_initConfig :
    Flapjack.Compiler.Inference.EnvRel.ienvToTenv
        Flapjack.Compiler.Inference.Infer.initConfig = primTenv := by
  simp [Flapjack.Compiler.Inference.EnvRel.ienvToTenv,
    Flapjack.Compiler.Inference.Infer.initConfig, primTenv, nsEmpty, nsMap.eq_1]

/-- Original `ienv_ok_init_config`: the initial inference environment is well
formed. HOL's `{}` is the empty identifier set, rendered as `fun _ => False`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "ienv_ok_init_config"]
theorem ienvOk_initConfig :
    Flapjack.Compiler.Inference.InferProps.ienvOk (fun _ => False)
        Flapjack.Compiler.Inference.Infer.initConfig := by
  have declarative := tenvOkPrimTenv
  refine ⟨?_, declarative.2.1, declarative.2.2⟩
  intro id v h
  cases id
  · simp [Flapjack.Compiler.Inference.Infer.initConfig, nsEmpty, nsLookup] at h
  · simp [Flapjack.Compiler.Inference.Infer.initConfig, nsEmpty, nsLookup] at h

/-- Original `env_rel_init_config`: the primitive declarative environment
relates to the initial inference environment. `env_rel` is expanded one level,
as in the other ports of the relation, to expose its fixed empty substitution. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "env_rel_init_config"
  (fmap_as_finite_support_result_observations := [Flapjack.HolFiniteMapExact.holEmpty])]
theorem envRelInitConfig :
    Flapjack.Compiler.Inference.InferProps.ienvOk (fun _ => False)
        Flapjack.Compiler.Inference.Infer.initConfig ∧
      tenvOk primTenv ∧
      (∀ path, nsLookupMod Flapjack.Compiler.Inference.Infer.initConfig.infV path = none ↔
        nsLookupMod primTenv.v path = none) ∧
      Flapjack.Compiler.Inference.EnvRel.envRelSoundModel HolFiniteMapExact.holEmpty
        Flapjack.Compiler.Inference.Infer.initConfig primTenv .empty ∧
      Flapjack.Compiler.Inference.EnvRel.envRelCompleteModel HolFiniteMapExact.holEmpty
        Flapjack.Compiler.Inference.Infer.initConfig primTenv .empty := by
  have result := Flapjack.Compiler.Inference.EnvRel.envRelTenvToIenv primTenv tenvOkPrimTenv
  rw [← initConfig_eq_tenvToIenv] at result
  exact result

/-- Original `inf_set_tids_ienv_init_config`: every type identifier of the
initial inference environment is below `start_type_id`, i.e. in HOL's
`count start_type_id`. The proof enumerates the primitive environments, as the
HOL `EVAL_TAC` script does. Length note: about 4x the HOL proof (9 lines) —
the extra lines are the three explicit namespace inductions that HOL's
`rpt conj_tac` automation collapses. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "inf_set_tids_ienv_init_config"]
theorem infSetTidsIenvInitConfig :
    Flapjack.Compiler.Inference.InferProps.infSetTidsIenv
      (fun id => id < Flapjack.Compiler.Inference.Infer.startTypeId)
      Flapjack.Compiler.Inference.Infer.initConfig := by
  unfold Flapjack.Compiler.Inference.InferProps.infSetTidsIenv
    Flapjack.Compiler.Inference.Infer.initConfig
  simp only [nsAll, primTenv, alistToNs, nsEmpty]
  refine ⟨?_, ?_, ?_⟩
  · -- type namespace
    intro id v h
    cases id with
    | long m id => simp [nsLookup] at h
    | short name =>
      repeat' first | split at h | subst v | simp_all
        [nsLookup, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.lookup, Flapjack.Compiler.Inference.InferProps.infSetTidsSubset,
          Flapjack.Compiler.Inference.InferProps.unconvertT,
          Flapjack.Compiler.Inference.InferProps.unconvertTList,
          Flapjack.Compiler.Inference.InferProps.infSetTids,
          Flapjack.Compiler.Inference.InferProps.infSetTidsList,
          Flapjack.Compiler.Inference.Infer.startTypeId]
  · -- constructor namespace
    intro id v h
    cases id with
    | long m id => simp [nsLookup] at h
    | short name =>
      repeat' first | split at h | subst v | simp_all
        [nsLookup, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.lookup, Flapjack.Compiler.Inference.InferProps.infSetTidsSubset,
          Flapjack.Compiler.Inference.InferProps.unconvertT,
          Flapjack.Compiler.Inference.InferProps.unconvertTList,
          Flapjack.Compiler.Inference.InferProps.infSetTids,
          Flapjack.Compiler.Inference.InferProps.infSetTidsList,
          Flapjack.Compiler.Inference.Infer.startTypeId]
  · -- value namespace
    intro id v h
    cases id with
    | long m id => simp [nsLookup] at h
    | short name =>
      repeat' first | split at h | subst v | simp_all [nsLookup]

/-- Original `check_ref_types_check_ref_types_TS`: the inference-side reference
check implies its declarative-environment analogue under `ienv_to_tenv`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "check_ref_types_check_ref_types_TS"]
theorem checkRefTypes_checkRefTypesTS
    (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (env : Flapjack.SemanticPrimitivesHOL.SemEnv Flapjack.SemanticPrimitivesHOL.Value)
    (x : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat) :
    checkRefTypes ienv env x →
      checkRefTypesTS (Flapjack.Compiler.Inference.EnvRel.ienvToTenv ienv) env x := by
  intro h
  obtain ⟨name, ty, loc⟩ := x
  unfold checkRefTypes at h
  obtain ⟨htypes, henv⟩ := h
  refine ⟨?_, henv⟩
  unfold Flapjack.Compiler.Inference.EnvRel.ienvToTenv
  rw [nsLookup_nsMap, htypes]
  simp [Flapjack.Compiler.Inference.EnvRel.convertTEqn.2, convertT_toType]

/-- Original `type_v_invert_strlit`: a string literal has type `Tstring`. HOL's
redundant `l = Litv (StrLit t)` binder is retained. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "type_v_invert_strlit"]
theorem typeV_invert_strlit (n : Nat) (ct : CtorTypes) (tenv : StoreTypes)
    (l : Flapjack.SemanticPrimitivesHOL.Value) (ty : SemanticT)
    (s : Flapjack.Basis.Pure.MlString.MlString)
    (h : l = .litv (.strLit s) ∧ TypeV n ct tenv l ty) : ty = Tstring := by
  obtain ⟨heq, typed⟩ := h
  subst l
  cases typed
  rfl

/-- Original `type_v_invert_exn`: a value carrying an exception stamp has type
`Tapp [] Texn_num`, because `ct_map_ok` forces exception constructors to have no
parameters and the exception type identifier. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "type_v_invert_exn"]
theorem typeV_invert_exn (n : Nat) (ct : CtorTypes) (tenv : StoreTypes)
    (l : Flapjack.SemanticPrimitivesHOL.Value) (ty : SemanticT) (s : Nat)
    (ls : List Flapjack.SemanticPrimitivesHOL.Value)
    (h : l = .conv (some (.exnStamp s)) ls ∧ ctMapOk ct ∧
      TypeV n ct tenv l ty) : ty = .app [] TexnNum := by
  obtain ⟨heq, ok, typed⟩ := h
  subst l
  cases typed with
  | constructor tvs ctors store vs params stamp args types id free arity values lookup =>
    obtain ⟨rfl, rfl⟩ := ok.2.1 s params types id lookup
    have hlen : args.length = 0 := by simpa using arity.symm
    rw [List.eq_nil_of_length_eq_zero hlen]

/-- Original `type_d_tids_disjoint`
(`cakeml/compiler/repl/repl_typesScript.sml:276`): every `type_d`/`type_ds`
derivation produces type ids disjoint from the primitive type ids
`{Tlist_num, Tbool_num} ∪ prim_type_nums`. HOL proves it with
`ho_match_mp_tac type_d_ind`; Lean recurses over `TypeD`/`TypeDs` with one
motive per family (the `type_d_weakening` pattern). Each `TypeD` rule either
produces no ids, carries the `fresh` premise (`datatype`), or unions the ids of
its sub-derivations, whose induction hypotheses are disjoint from the fixed
primitive set. HOL's `DISJOINT` is rendered with the reviewed
`disjointTypeIds` predicate over `TypeIds` (the same rendering the
`TypeD`/`TypeDs` constructors use for their disjointness premises), and
`set (Tlist_num::Tbool_num::prim_type_nums)` as the predicate
`fun id => id ∈ TlistNum :: TboolNum :: primTypeNums`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "type_d_tids_disjoint"]
theorem typeDTidsDisjoint :
    (∀ (b : Bool) (tenv : TypeEnv) (d : AstHOL.Dec) (tids : TypeIds) (tenv' : TypeEnv),
        TypeD b tenv d tids tenv' →
        disjointTypeIds tids (fun id => id ∈ TlistNum :: TboolNum :: primTypeNums)) ∧
    (∀ (b : Bool) (tenv : TypeEnv) (ds : List AstHOL.Dec) (tids : TypeIds)
        (tenv' : TypeEnv),
        TypeDs b tenv ds tids tenv' →
        disjointTypeIds tids (fun id => id ∈ TlistNum :: TboolNum :: primTypeNums)) := by
  refine ⟨?_, ?_⟩
  all_goals
    intro b tenv d tids tenv' typed
    let P := fun (env : TypeEnv) (d : AstHOL.Dec) (ids : TypeIds) (env' : TypeEnv)
      (_ : TypeD b env d ids env') =>
      disjointTypeIds ids (fun id => id ∈ TlistNum :: TboolNum :: primTypeNums)
    let Ps := fun (env : TypeEnv) (ds : List AstHOL.Dec) (ids : TypeIds) (env' : TypeEnv)
      (_ : TypeDs b env ds ids env') =>
      disjointTypeIds ids (fun id => id ∈ TlistNum :: TboolNum :: primTypeNums)
    first
    | refine TypeD.rec (motive_1 := P) (motive_2 := Ps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeDs.rec (motive_1 := P) (motive_2 := Ps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    all_goals dsimp only [P, Ps] at *
    case refine_1 =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ id h _
      exact h
    case refine_2 =>
      intro _ _ _ _ _ _ _ _ _ _ id h _
      exact h
    case refine_3 =>
      intro _ _ _ _ _ _ _ id h _
      exact h
    case refine_4 =>
      intro _ _ _ _ _ _ fresh _ _ _
      exact fresh
    case refine_5 =>
      intro _ _ _ _ _ _ _ _ id h _
      exact h
    case refine_6 =>
      intro _ _ _ _ _ _ id h _
      exact h
    case refine_7 =>
      intro _ _ _ _ _ _ ih
      exact ih
    case refine_8 =>
      intro _ _ _ _ _ _ _ _ _ _ ihf ihs id h hc
      rcases h with h | h
      · exact ihf id h hc
      · exact ihs id h hc
    case refine_9 =>
      intro _ id h _
      exact h
    case refine_10 =>
      intro _ _ _ _ _ _ _ _ _ _ ihh iht id h hc
      rcases h with h | h
      · exact ihh id h hc
      · exact iht id h hc

/-- Original `count_id_MORE` (`cakeml/compiler/repl/repl_typesScript.sml:820`):
a set contained in `count id` stays contained in `count id'` when `id ≤ id'`.
HOL's `count n = {m | m < n}` (`count_def`) is rendered as the predicate
`fun m => m < n` and `⊆` as `Set.Subset`, so the statement is
`tids ⊆ {m | m < id} ∧ id ≤ id' → tids ⊆ {m | m < id'}` with HOL's
conjunction premise kept as one hypothesis. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "count_id_MORE"]
theorem countIdMore (tids : Set Nat) (id id' : Nat)
    (h : tids ⊆ (fun m => m < id) ∧ id ≤ id') :
    tids ⊆ (fun m => m < id') := by
  obtain ⟨subset, bound⟩ := h
  intro m hm
  exact Nat.lt_of_lt_of_le (subset hm) bound

/-- Original `ref_lookup_ok_store_assign`
(`cakeml/compiler/repl/repl_typesScript.sml:287`): assigning a string-literal
reference at a recorded location preserves every `ref_lookup_ok` entry. HOL's
conjunction premise is kept as one hypothesis; `EVERY` is the pointwise
membership form on the Prop-valued `refLookupOk`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "ref_lookup_ok_store_assign"]
theorem refLookupOk_storeAssign
    (store : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (rs : List (Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat))
    (n : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString)
    (loc : Nat) (t : Flapjack.Basis.Pure.MlString.MlString)
    (newStore : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (h : (∀ e ∈ rs, refLookupOk store e) ∧ (n, .str, loc) ∈ rs ∧
      Flapjack.SemanticPrimitivesHOL.storeAssign loc
        (.refv (.litv (.strLit t))) store = some newStore) :
    ∀ e ∈ rs, refLookupOk newStore e := by
  obtain ⟨every, mem, assign⟩ := h
  simp only [Flapjack.SemanticPrimitivesHOL.storeAssign] at assign
  cases hget : store[loc]? with
  | none => simp [hget] at assign
  | some old =>
    cases hsame : Flapjack.SemanticPrimitivesHOL.storeValueSameType old
        (.refv (.litv (.strLit t))) with
    | false => simp [hget, hsame] at assign
    | true =>
      have hset : store.set loc (.refv (.litv (.strLit t))) = newStore := by
        simpa [hget, hsame] using assign
      have hbound : loc < store.length := (List.getElem?_eq_some_iff.mp hget).1
      intro e he
      by_cases hloc : e.2.2 = loc
      · obtain ⟨ve, hve, hbE, hsE, hxE⟩ := every e he
        obtain ⟨vs, hvs, -, hsS, -⟩ := every (n, .str, loc) mem
        rw [hloc] at hve
        have hveq : vs = ve := by
          rw [hvs] at hve
          simpa using hve
        obtain ⟨t', ht'⟩ := hsS rfl
        rw [← hset]
        unfold refLookupOk
        cases hty : e.2.1
        · exfalso
          have hb := hbE hty
          rcases hb with hb | hb
          · rw [← hveq, ht'] at hb
            simp [Flapjack.SemanticPrimitivesHOL.boolValue] at hb
          · rw [← hveq, ht'] at hb
            simp [Flapjack.SemanticPrimitivesHOL.boolValue] at hb
        · refine ⟨.litv (.strLit t), ?_, ?_, ?_, ?_⟩
          · rw [Flapjack.SemanticPrimitivesHOL.storeLookup, hloc,
              List.getElem?_set_self hbound]
          · intro h
            simp at h
          · intro _
            exact ⟨t, rfl⟩
          · intro h
            simp at h
        · exfalso
          obtain ⟨s, ls, hx⟩ := hxE hty
          rw [← hveq, ht'] at hx
          simp at hx
      · obtain ⟨v, hlookup, hb, hs, hx⟩ := every e he
        rw [← hset]
        unfold refLookupOk
        refine ⟨v, ?_, hb, hs, hx⟩
        rw [Flapjack.SemanticPrimitivesHOL.storeLookup,
          List.getElem?_set_ne (Ne.symm hloc)]
        simpa only [Flapjack.SemanticPrimitivesHOL.storeLookup] using hlookup

/-- Canonical-map witness for the `type_s_store_assign_StrLit` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_storeAssign_strLit_ctMap
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent)) :
    Flapjack.holFiniteMapofBroad (Flapjack.holFiniteMaptoBroadlookup ctMap)
      ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_s_store_assign_StrLit` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_storeAssign_strLit_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    Flapjack.holFiniteMapofBroad (Flapjack.holFiniteMaptoBroadlookup tenvS)
      tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_s_store_assign_StrLit`
(`cakeml/compiler/repl/repl_typesScript.sml:357`): assigning a string-literal
reference at a location recorded as a `Str` reference preserves the store
typing. HOL's conjunction premise is kept as one hypothesis; `type_s` is the
tagged `typeS`, `store_assign` the tagged `storeAssign`, and `ref_lookup_ok`
the tagged `refLookupOk` (with `EVERY` as the pointwise membership form). -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "type_s_store_assign_StrLit"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeS_storeAssign_strLit
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent))
    (st : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (tenvS : HolFiniteMapExact Nat StoreT)
    (rs : List (Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat))
    (n : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString)
    (loc : Nat) (t : Flapjack.Basis.Pure.MlString.MlString)
    (newSt : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (h : typeS ctMap st tenvS ∧ (∀ e ∈ rs, refLookupOk st e) ∧
      (n, .str, loc) ∈ rs ∧
      Flapjack.SemanticPrimitivesHOL.storeAssign loc
        (.refv (.litv (.strLit t))) st = some newSt) :
    typeS ctMap newSt tenvS := by
  obtain ⟨ts, every, mem, assign⟩ := h
  simp only [Flapjack.SemanticPrimitivesHOL.storeAssign] at assign
  cases hget : st[loc]? with
  | none => simp [hget] at assign
  | some old =>
    cases hsame : Flapjack.SemanticPrimitivesHOL.storeValueSameType old
        (.refv (.litv (.strLit t))) with
    | false => simp [hget, hsame] at assign
    | true =>
      have hset : st.set loc (.refv (.litv (.strLit t))) = newSt := by
        simpa [hget, hsame] using assign
      have hbound : loc < st.length := (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨v₀, hv₀, -, hs₀, -⟩ := every (n, .str, loc) mem
      obtain ⟨t₀, ht₀⟩ := hs₀ rfl
      have hlk : Flapjack.SemanticPrimitivesHOL.storeLookup loc st = some old := by
        rw [Flapjack.SemanticPrimitivesHOL.storeLookup]
        exact hget
      rw [hlk] at hv₀
      have holdEq : old = .refv (.litv (.strLit t₀)) := by
        rw [ht₀] at hv₀
        simpa using hv₀
      have hex : ∀ l,
          (∃ v, Flapjack.SemanticPrimitivesHOL.storeLookup l newSt = some v) ↔
            l < st.length := by
        intro l
        rw [← hset, Flapjack.SemanticPrimitivesHOL.storeLookup]
        constructor
        · rintro ⟨v, hv⟩
          simpa [List.length_set] using (List.getElem?_eq_some_iff.mp hv).1
        · intro h
          exact ⟨_, List.getElem?_eq_some_iff.mpr
            ⟨by simpa [List.length_set] using h, rfl⟩⟩
      have hexSt : ∀ l,
          (∃ v, Flapjack.SemanticPrimitivesHOL.storeLookup l st = some v) ↔
            l < st.length := by
        intro l
        rw [Flapjack.SemanticPrimitivesHOL.storeLookup]
        constructor
        · rintro ⟨v, hv⟩
          exact (List.getElem?_eq_some_iff.mp hv).1
        · intro h
          exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩⟩
      intro l
      constructor
      · constructor
        · intro ⟨t', ht'⟩
          exact (hex l).mpr ((hexSt l).mp ((ts l).1.mp ⟨t', ht'⟩))
        · intro hv
          exact (ts l).1.mpr ((hexSt l).mpr ((hex l).mp hv))
      · intro t' v' hpair
        obtain ⟨ht', hv'⟩ := hpair
        by_cases hloc : l = loc
        · rw [hloc] at ht' hv'
          rw [← hset, Flapjack.SemanticPrimitivesHOL.storeLookup,
            List.getElem?_set_self hbound] at hv'
          have hvEq : v' = .refv (.litv (.strLit t)) := by
            simpa using hv'.symm
          rw [hvEq]
          have hsvOld := (ts loc).2 t' old ⟨ht', hlk⟩
          rw [holdEq] at hsvOld
          cases t' with
          | refT t'' =>
            simp only [typeSv] at hsvOld ⊢
            have hstr := typeV_invert_strlit 0 ctMap tenvS
              (.litv (.strLit t₀)) t'' t₀ ⟨rfl, hsvOld⟩
            subst hstr
            exact .stringLit 0 ctMap tenvS t
          | w8arrayT => simp only [typeSv] at hsvOld
          | varrayT t'' => simp only [typeSv] at hsvOld
        · have hsetNe : (st.set loc (.refv (.litv (.strLit t))))[l]? = st[l]? :=
            List.getElem?_set_ne (Ne.symm hloc)
          rw [← hset, Flapjack.SemanticPrimitivesHOL.storeLookup, hsetNe] at hv'
          exact (ts l).2 t' v' ⟨ht', by
            rw [Flapjack.SemanticPrimitivesHOL.storeLookup]
            exact hv'⟩

/-- Canonical-map witness for the `ref_lookup_ok_store_assign_exn` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_refLookupOk_storeAssign_exn_ctMap
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent)) :
    Flapjack.holFiniteMapofBroad (Flapjack.holFiniteMaptoBroadlookup ctMap)
      ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `ref_lookup_ok_store_assign_exn` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_refLookupOk_storeAssign_exn_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    Flapjack.holFiniteMapofBroad (Flapjack.holFiniteMaptoBroadlookup tenvS)
      tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Type inversion for the exception assign: a value typed at `Tapp [] Texn_num`
must be a constructor application carrying an exception stamp (the other
constructors have distinct type identifiers, and a type stamp cannot carry a
primitive type identifier). -/
private theorem typeVExnConvAux
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (e : Flapjack.SemanticPrimitivesHOL.Value)
    (ty : SemanticT) (typed : TypeV 0 ctMap tenvS e ty) (hTy : ty = .app [] TexnNum)
    (ok : ctMapOk ctMap) :
    ∃ s ls, e = .conv (some (.exnStamp s)) ls := by
  cases typed with
  | intLit tvs ctors store n =>
    exact absurd hTy (by simp [TintNum, TexnNum])
  | charLit tvs ctors store c =>
    exact absurd hTy (by simp [TcharNum, TexnNum])
  | stringLit tvs ctors store s =>
    exact absurd hTy (by simp [TstringNum, TexnNum])
  | word8Lit tvs ctors store w =>
    exact absurd hTy (by simp [Tword8Num, TexnNum])
  | word64Lit tvs ctors store w =>
    exact absurd hTy (by simp [Tword64Num, TexnNum])
  | float64Lit tvs ctors store w =>
    exact absurd hTy (by simp [TdoubleNum, TexnNum])
  | constructor tvs ctors store vs params stamp args types id free arity values lookup =>
    simp only [SemanticT.app.injEq] at hTy
    obtain ⟨rfl, rfl⟩ := hTy
    cases stamp with
    | exnStamp s => exact ⟨s, vs, rfl⟩
    | typeStamp cn id' =>
      exact absurd (ok.2.2.1 cn id' params types TexnNum lookup)
        (by simp [TexnNum, primTypeNums])
  | tuple tvs ctors store vs types values =>
    exact absurd hTy (by simp [TtupNum, TexnNum])
  | closure tvs ctors store env tenv localEnv name body t1 t2 tenvOk localOk closed
      constructors values free bodyType =>
    exact absurd hTy (by simp [TfnNum, TexnNum])
  | recclosure tvs ctors store env funs name t tenv localEnv bindings tenvOk localOk
      closed constructors values typed lookup distinct member =>
    obtain ⟨t₁, t₂, ht, -⟩ := Flapjack.TypeSysProps.typeFunsTfn tenv
      (bindVarList 0 bindings (bindTvar 0 localEnv)) funs bindings ty name ⟨typed, lookup⟩
    rw [ht] at hTy
    exact absurd hTy (by simp [TexnNum])
  | reference tvs ctors store n t free lookup =>
    exact absurd hTy (by simp [TrefNum, TexnNum])
  | byteArray tvs ctors store n lookup =>
    exact absurd hTy (by simp [Tword8arrayNum, TexnNum])
  | array tvs ctors store n t free lookup =>
    exact absurd hTy (by simp [TarrayNum, TexnNum])
  | vector tvs ctors store vs t free values =>
    exact absurd hTy (by simp [TvectorNum, TexnNum])

/-- Original `ref_lookup_ok_store_assign_exn`
(`cakeml/compiler/repl/repl_typesScript.sml:314`): assigning an exception value
whose type is `Tapp [] Texn_num` at a location recorded as an `Exn` reference
preserves every `ref_lookup_ok` entry. The value's type inversion (`type_v` at
`Tapp [] Texn_num`) plus `ct_map_ok` force it to be a `Conv` carrying an
exception stamp. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "ref_lookup_ok_store_assign_exn"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem refLookupOk_storeAssign_exn
    (store : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (rs : List (Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat))
    (n : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString)
    (loc : Nat)
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (e : Flapjack.SemanticPrimitivesHOL.Value)
    (newStore : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (h : (∀ x ∈ rs, refLookupOk store x) ∧ (n, .exn, loc) ∈ rs ∧
      TypeV 0 ctMap tenvS e (.app [] TexnNum) ∧ ctMapOk ctMap ∧
      Flapjack.SemanticPrimitivesHOL.storeAssign loc (.refv e) store = some newStore) :
    ∀ x ∈ rs, refLookupOk newStore x := by
  obtain ⟨every, mem, typed, ok, assign⟩ := h
  simp only [Flapjack.SemanticPrimitivesHOL.storeAssign] at assign
  cases hget : store[loc]? with
  | none => simp [hget] at assign
  | some old =>
    cases hsame : Flapjack.SemanticPrimitivesHOL.storeValueSameType old (.refv e) with
    | false => simp [hget, hsame] at assign
    | true =>
      have hset : store.set loc (.refv e) = newStore := by
        simpa [hget, hsame] using assign
      have hbound : loc < store.length := (List.getElem?_eq_some_iff.mp hget).1
      have hconv := typeVExnConvAux ctMap tenvS e (.app [] TexnNum) typed rfl ok
      intro x hx
      by_cases hloc : x.2.2 = loc
      · obtain ⟨v₀, hv₀, -, -, hx₀⟩ := every (n, .exn, loc) mem
        obtain ⟨s₀, ls₀, hs₀⟩ := hx₀ rfl
        unfold refLookupOk
        rw [hloc, ← hset]
        cases hty : x.2.1
        · exfalso
          obtain ⟨v₁, hv₁, hb₁, -, -⟩ := every x hx
          rw [hloc] at hv₁
          rw [hv₀] at hv₁
          have hveq : v₀ = v₁ := by simpa using hv₁
          have hb := hb₁ hty
          rw [← hveq, hs₀] at hb
          simp [Flapjack.SemanticPrimitivesHOL.boolValue] at hb
        · exfalso
          obtain ⟨v₁, hv₁, -, hs₁, -⟩ := every x hx
          rw [hloc] at hv₁
          rw [hv₀] at hv₁
          have hveq : v₀ = v₁ := by simpa using hv₁
          obtain ⟨t', ht'⟩ := hs₁ hty
          rw [← hveq, hs₀] at ht'
          simp at ht'
        · refine ⟨e, ?_, ?_, ?_, ?_⟩
          · rw [Flapjack.SemanticPrimitivesHOL.storeLookup, List.getElem?_set_self hbound]
          · intro h
            simp at h
          · intro h
            simp at h
          · intro _
            exact hconv
      · obtain ⟨v, hlookup, hb, hs, hxE⟩ := every x hx
        unfold refLookupOk
        rw [← hset]
        refine ⟨v, ?_, hb, hs, hxE⟩
        rw [Flapjack.SemanticPrimitivesHOL.storeLookup,
          List.getElem?_set_ne (Ne.symm hloc)]
        simpa only [Flapjack.SemanticPrimitivesHOL.storeLookup] using hlookup

/-- Canonical-map witness for the `type_s_store_assign_exn` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_storeAssign_exn_ctMap
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent)) :
    Flapjack.holFiniteMapofBroad (Flapjack.holFiniteMaptoBroadlookup ctMap)
      ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_s_store_assign_exn` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_storeAssign_exn_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    Flapjack.holFiniteMapofBroad (Flapjack.holFiniteMaptoBroadlookup tenvS)
      tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_s_store_assign_exn`
(`cakeml/compiler/repl/repl_typesScript.sml:383`): assigning an exception-typed
value at a location recorded as an `Exn` reference preserves the store typing.
The recorded `Exn` entry forces the old value there to be a `Conv`, whose
recorded type is `Tapp [] Texn_num` by `type_v_invert_exn`; the assigned value
already has that type. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "type_s_store_assign_exn"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeS_storeAssign_exn
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
        (List Flapjack.Basis.Pure.MlString.MlString × List SemanticT × TypeIdent))
    (st : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (tenvS : HolFiniteMapExact Nat StoreT)
    (rs : List (Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString × SimpleType × Nat))
    (n : Ident Flapjack.Basis.Pure.MlString.MlString
        Flapjack.Basis.Pure.MlString.MlString)
    (loc : Nat) (e : Flapjack.SemanticPrimitivesHOL.Value)
    (newSt : Flapjack.SemanticPrimitivesHOL.Store Flapjack.SemanticPrimitivesHOL.Value)
    (h : typeS ctMap st tenvS ∧ (∀ x ∈ rs, refLookupOk st x) ∧
      (n, .exn, loc) ∈ rs ∧ ctMapOk ctMap ∧
      TypeV 0 ctMap tenvS e (.app [] TexnNum) ∧
      Flapjack.SemanticPrimitivesHOL.storeAssign loc (.refv e) st = some newSt) :
    typeS ctMap newSt tenvS := by
  obtain ⟨ts, every, mem, ok, typed, assign⟩ := h
  simp only [Flapjack.SemanticPrimitivesHOL.storeAssign] at assign
  cases hget : st[loc]? with
  | none => simp [hget] at assign
  | some old =>
    cases hsame : Flapjack.SemanticPrimitivesHOL.storeValueSameType old (.refv e) with
    | false => simp [hget, hsame] at assign
    | true =>
      have hset : st.set loc (.refv e) = newSt := by
        simpa [hget, hsame] using assign
      have hbound : loc < st.length := (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨v₀, hv₀, -, -, hx₀⟩ := every (n, .exn, loc) mem
      obtain ⟨s₀, ls₀, hs₀⟩ := hx₀ rfl
      have hlk : Flapjack.SemanticPrimitivesHOL.storeLookup loc st = some old := by
        rw [Flapjack.SemanticPrimitivesHOL.storeLookup]
        exact hget
      rw [hlk] at hv₀
      have holdEq : old = .refv (.conv (some (.exnStamp s₀)) ls₀) := by
        rw [hs₀] at hv₀
        simpa using hv₀
      have hex : ∀ l,
          (∃ v, Flapjack.SemanticPrimitivesHOL.storeLookup l newSt = some v) ↔
            l < st.length := by
        intro l
        rw [← hset, Flapjack.SemanticPrimitivesHOL.storeLookup]
        constructor
        · rintro ⟨v, hv⟩
          simpa [List.length_set] using (List.getElem?_eq_some_iff.mp hv).1
        · intro h
          exact ⟨_, List.getElem?_eq_some_iff.mpr
            ⟨by simpa [List.length_set] using h, rfl⟩⟩
      have hexSt : ∀ l,
          (∃ v, Flapjack.SemanticPrimitivesHOL.storeLookup l st = some v) ↔
            l < st.length := by
        intro l
        rw [Flapjack.SemanticPrimitivesHOL.storeLookup]
        constructor
        · rintro ⟨v, hv⟩
          exact (List.getElem?_eq_some_iff.mp hv).1
        · intro h
          exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩⟩
      intro l
      constructor
      · constructor
        · intro ⟨t', ht'⟩
          exact (hex l).mpr ((hexSt l).mp ((ts l).1.mp ⟨t', ht'⟩))
        · intro hv
          exact (ts l).1.mpr ((hexSt l).mpr ((hex l).mp hv))
      · intro t' v' hpair
        obtain ⟨ht', hv'⟩ := hpair
        by_cases hloc : l = loc
        · rw [hloc] at ht' hv'
          rw [← hset, Flapjack.SemanticPrimitivesHOL.storeLookup,
            List.getElem?_set_self hbound] at hv'
          have hvEq : v' = .refv e := by
            simpa using hv'.symm
          rw [hvEq]
          have hsvOld := (ts loc).2 t' old ⟨ht', hlk⟩
          rw [holdEq] at hsvOld
          cases t' with
          | refT t'' =>
            simp only [typeSv] at hsvOld ⊢
            have hinv := typeV_invert_exn 0 ctMap tenvS
              (.conv (some (.exnStamp s₀)) ls₀) t'' s₀ ls₀ ⟨rfl, ok, hsvOld⟩
            subst hinv
            exact typed
          | w8arrayT => simp only [typeSv] at hsvOld
          | varrayT t'' => simp only [typeSv] at hsvOld
        · have hsetNe : (st.set loc (.refv e))[l]? = st[l]? :=
            List.getElem?_set_ne (Ne.symm hloc)
          rw [← hset, Flapjack.SemanticPrimitivesHOL.storeLookup, hsetNe] at hv'
          exact (ts l).2 t' v' ⟨ht', by
            rw [Flapjack.SemanticPrimitivesHOL.storeLookup]
            exact hv'⟩

end Flapjack.Compiler.Repl.ReplTypes
