module

public import Flapjack.PrimTypesHOL
public import Flapjack.PrimTypesHOL.Types
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.AlistAll2
public import Flapjack.NamespaceProps.Sub
public import Flapjack.NamespaceProps.Empty
public import Flapjack.FiniteMap.AlistExact
public import Flapjack.FiniteMap.ComposeExact
public import Flapjack.FiniteMap.RangeExact
public import Flapjack.Misc.SetCoe
public import Flapjack.Misc.Option

@[expose] public section

/-! The primitive source environment used to initialize the semantics. -/
namespace Flapjack.PrimSemEnv
open Flapjack Flapjack.PrimTypesHOL Flapjack.SemanticPrimitivesHOL
  Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSoundInvariants
  Flapjack.HolFiniteMapExact

/-- Evaluating the primitive declarations constructs the original exception,
boolean and list constructors, preserving the supplied FFI state. The evaluator
dependency inherits the real-number model assumption in SOUNDNESS item 8. -/
@[hol "cakeml/semantics/proofs/primSemEnvScript.sml" "prim_sem_env_eq"]
theorem primSemEnvEq {σ : Type} (ffi : HolFfiState σ) :
    primSemEnv ffi = some
      ({ clock := 0, refs := [], ffi := ffi, nextTypeStamp := 2,
         nextExnStamp := 4, evalState := none },
       { v := .bind [] [],
         c := .bind [
           (ofString "::", (2, .typeStamp (ofString "::") 1)),
           (ofString "[]", (0, .typeStamp (ofString "[]") 1)),
           (ofString "True", (0, .typeStamp (ofString "True") 0)),
           (ofString "False", (0, .typeStamp (ofString "False") 0)),
           (ofString "Subscript", (0, .exnStamp 3)),
           (ofString "Div", (0, .exnStamp 2)),
           (ofString "Chr", (0, .exnStamp 1)),
           (ofString "Bind", (0, .exnStamp 0))] [] }) := by
  have boolNames : ofString "False" ≠ ofString "True" := by decide
  have listNames : ofString "[]" ≠ ofString "::" := by decide
  simp [primSemEnv, addToSemEnv, primTypesProgram, EvaluateHOL.evaluateDecs,
    EvaluateHOL.fixClock, extendDecEnv, combineDecResult, checkDupCtors, buildTdefs,
    buildConstrs, nsSing, nsAppend, nsEmpty, alistToNs, boolNames, listNames]

private def primCtMapEntries :
    List (Stamp × (List MlString × List SemanticT × TypeIdent)) :=
  [ (bindStamp, ([], [], TexnNum)),
    (divStamp, ([], [], TexnNum)),
    (chrStamp, ([], [], TexnNum)),
    (subscriptStamp, ([], [], TexnNum)),
    (.typeStamp (ofString "[]") listTypeNum, ([ofString "'a"], [], TlistNum)),
    (.typeStamp (ofString "::") listTypeNum,
      ([ofString "'a"], [.var (ofString "'a"), Tlist (.var (ofString "'a"))],
        TlistNum)),
    (.typeStamp (ofString "True") boolTypeNum, ([], [], TboolNum)),
    (.typeStamp (ofString "False") boolTypeNum, ([], [], TboolNum)) ]

private noncomputable def primCtMap :
    HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent) :=
  HolFiniteMapExact.alistToFmap primCtMapEntries

private abbrev primEnvValue : SemEnv Value :=
  { v := .bind [] [],
    c := .bind
      [(ofString "::", (2, .typeStamp (ofString "::") 1)),
       (ofString "[]", (0, .typeStamp (ofString "[]") 1)),
       (ofString "True", (0, .typeStamp (ofString "True") 0)),
       (ofString "False", (0, .typeStamp (ofString "False") 0)),
       (ofString "Subscript", (0, .exnStamp 3)),
       (ofString "Div", (0, .exnStamp 2)),
       (ofString "Chr", (0, .exnStamp 1)),
       (ofString "Bind", (0, .exnStamp 0))] [] }

private theorem primCtMap_lookup_mem
    {stamp : Stamp} {v : List MlString × List SemanticT × TypeIdent}
    (h : primCtMap.lookup stamp = some v) :
    (stamp = bindStamp ∧ v = ([], [], TexnNum)) ∨
    (stamp = divStamp ∧ v = ([], [], TexnNum)) ∨
    (stamp = chrStamp ∧ v = ([], [], TexnNum)) ∨
    (stamp = subscriptStamp ∧ v = ([], [], TexnNum)) ∨
    (stamp = .typeStamp (ofString "[]") listTypeNum ∧
       v = ([ofString "'a"], [], TlistNum)) ∨
    (stamp = .typeStamp (ofString "::") listTypeNum ∧
       v = ([ofString "'a"],
          [.var (ofString "'a"), Tlist (.var (ofString "'a"))], TlistNum)) ∨
    (stamp = .typeStamp (ofString "True") boolTypeNum ∧
       v = ([], [], TboolNum)) ∨
    (stamp = .typeStamp (ofString "False") boolTypeNum ∧
       v = ([], [], TboolNum)) := by
  unfold primCtMap at h
  have hm := HolFiniteMapExact.lookup_alistToFmap_mem primCtMapEntries stamp v h
  simp [primCtMapEntries, List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals simp [bindStamp, divStamp, chrStamp, subscriptStamp]

private theorem primCtMap_lookup_all :
    primCtMap.lookup bindStamp = some ([], [], TexnNum) ∧
    primCtMap.lookup divStamp = some ([], [], TexnNum) ∧
    primCtMap.lookup chrStamp = some ([], [], TexnNum) ∧
    primCtMap.lookup subscriptStamp = some ([], [], TexnNum) ∧
    primCtMap.lookup (.typeStamp (ofString "[]") listTypeNum) =
      some ([ofString "'a"], [], TlistNum) ∧
    primCtMap.lookup (.typeStamp (ofString "::") listTypeNum) =
      some ([ofString "'a"],
        [.var (ofString "'a"), Tlist (.var (ofString "'a"))], TlistNum) ∧
    primCtMap.lookup (.typeStamp (ofString "True") boolTypeNum) =
      some ([], [], TboolNum) ∧
    primCtMap.lookup (.typeStamp (ofString "False") boolTypeNum) =
      some ([], [], TboolNum) := by
  have h1 : ofString "::" ≠ ofString "[]" := by decide
  have h2 : ofString "True" ≠ ofString "::" := by decide
  have h3 : ofString "True" ≠ ofString "[]" := by decide
  have h4 : ofString "False" ≠ ofString "True" := by decide
  have h5 : ofString "False" ≠ ofString "::" := by decide
  have h6 : ofString "False" ≠ ofString "[]" := by decide
  simp [primCtMap, primCtMapEntries, bindStamp, divStamp, chrStamp,
    subscriptStamp, HolFiniteMapExact.alistToFmap, FUPDATE_LIST_HOL, FUPDATE_HOL,
    listTypeNum, boolTypeNum, TboolNum, TexnNum, TlistNum, h1, h2, h3, h4, h5, h6]

private theorem primCtMap_lookup_none_bool (cn : MlString)
    (h : cn ≠ ofString "True" ∧ cn ≠ ofString "False") :
    primCtMap.lookup (.typeStamp cn boolTypeNum) = none := by
  cases hlook : primCtMap.lookup (.typeStamp cn boolTypeNum) with
  | none => rfl
  | some v =>
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
      ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
    all_goals simp_all [boolTypeNum, bindStamp, divStamp, chrStamp, subscriptStamp,
      listTypeNum]

private theorem primCtMap_lookup_none_list (cn : MlString)
    (h : cn ≠ ofString "::" ∧ cn ≠ ofString "[]") :
    primCtMap.lookup (.typeStamp cn listTypeNum) = none := by
  cases hlook : primCtMap.lookup (.typeStamp cn listTypeNum) with
  | none => rfl
  | some v =>
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
      ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
    all_goals simp_all [boolTypeNum, bindStamp, divStamp, chrStamp, subscriptStamp,
      listTypeNum]

private theorem primCtMap_ok : ctMapOk primCtMap := by
  unfold ctMapOk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro stamp tvs ts ti hlook t ht
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
      ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    all_goals
      simp only [Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      simp_all [Tlist]
    rcases ht with rfl | rfl
    · simp [checkFreevars]
    · simp [checkFreevars, checkFreevarsList]
  · intro ex tvs ts ti hlook
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ |
      ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩
    all_goals simp_all [bindStamp, divStamp, chrStamp, subscriptStamp, boolTypeNum,
      listTypeNum, TlistNum, TboolNum, TexnNum]
  · intro cn id tvs ts ti hlook
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ |
      ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩
    all_goals simp_all [bindStamp, divStamp, chrStamp, subscriptStamp, boolTypeNum,
      listTypeNum, TlistNum, TboolNum, TexnNum, primTypeNums, TarrayNum, TcharNum,
      TfnNum, TintNum, TrefNum, TstringNum, TtupNum, TvectorNum, Tword64Num,
      Tword8Num, Tword8arrayNum, TdoubleNum]
  · intro stamp1 tvs1 ts1 ti stamp2 tvs2 ts2 hpair
    obtain ⟨hlook1, hlook2⟩ := hpair
    have hm1 := primCtMap_lookup_mem hlook1
    have hm2 := primCtMap_lookup_mem hlook2
    rcases hm1 with ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩ |
      ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩
    all_goals
      rcases hm2 with ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩ |
        ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩
    all_goals simp_all [sameType, bindStamp, divStamp, chrStamp, subscriptStamp,
      boolTypeNum, listTypeNum, TlistNum, TboolNum, TexnNum]

private theorem primCtMap_hasBools : ctMapHasBools primCtMap := by
  rcases primCtMap_lookup_all with ⟨_, _, _, _, _, _, h7, h8⟩
  exact ⟨h7, h8, primCtMap_lookup_none_bool⟩

private theorem primCtMap_hasExns : ctMapHasExns primCtMap := by
  rcases primCtMap_lookup_all with ⟨h1, h2, h3, h4, _, _, _, _⟩
  exact ⟨h1, h3, h2, h4⟩

private theorem primCtMap_hasLists : ctMapHasLists primCtMap := by
  rcases primCtMap_lookup_all with ⟨_, _, _, _, h5, h6, _, _⟩
  exact ⟨h5, h6, primCtMap_lookup_none_list⟩

private theorem primCtMap_good : goodCtMap primCtMap :=
  ⟨primCtMap_ok, primCtMap_hasBools, primCtMap_hasExns, primCtMap_hasLists⟩

private theorem primCtMap_consistent {σ : Type} (typeIds : Nat → Prop)
    (st : State σ) (hType : st.nextTypeStamp = 2) (hExn : st.nextExnStamp = 4)
    (hdisj : disjointTypeIds typeIds
      (fun id => id ∈ [TlistNum, TboolNum, TexnNum])) :
    consistentCtMap st typeIds primCtMap := by
  unfold consistentCtMap
  refine ⟨?_, ?_⟩
  · intro id htype hex
    obtain ⟨stamp, a, b, hlook⟩ := hex
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ |
      ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    all_goals
      simp only [Prod.mk.injEq] at hv
      rcases hv with ⟨_, _, hid⟩
      subst hid
      exact hdisj _ htype (by simp [TlistNum, TboolNum, TexnNum])
  · intro cn id
    refine ⟨?_, ?_⟩
    · intro hne
      cases hlook : primCtMap.lookup (.typeStamp cn id) with
      | none => exact absurd hlook hne
      | some v =>
        have hm := primCtMap_lookup_mem hlook
        rcases hm with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
          ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
        all_goals
          simp_all [listTypeNum, boolTypeNum, bindStamp, divStamp, chrStamp,
            subscriptStamp]
    · intro hne
      cases hlook : primCtMap.lookup (.exnStamp id) with
      | none => exact absurd hlook hne
      | some v =>
        have hm := primCtMap_lookup_mem hlook
        rcases hm with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
          ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
        all_goals
          simp_all [listTypeNum, boolTypeNum, bindStamp, divStamp, chrStamp,
            subscriptStamp]

private theorem primTenv_ok : tenvOk primTenv := by
  unfold tenvOk tenvValOk tenvCtorOk tenvAbbrevOk
  refine ⟨?_, ?_, ?_⟩
  · intro id value found
    cases id
    all_goals simp [primTenv, nsEmpty, nsLookup, List.lookup] at found
  · apply nsAllAlistToNs
    intro entry hmem
    simp at hmem
    rcases hmem with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    all_goals simp [checkFreevars, checkFreevarsList]
  · apply nsAllAlistToNs
    intro entry hmem
    simp at hmem
    rcases hmem with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    all_goals simp [checkFreevars, checkFreevarsList]

private theorem primEnv_ctors_related :
    nsAll2 (typeCtor primCtMap)
      (alistToNs
        [(ofString "::", (2, .typeStamp (ofString "::") 1)),
         (ofString "[]", (0, .typeStamp (ofString "[]") 1)),
         (ofString "True", (0, .typeStamp (ofString "True") 0)),
         (ofString "False", (0, .typeStamp (ofString "False") 0)),
         (ofString "Subscript", (0, .exnStamp 3)),
         (ofString "Div", (0, .exnStamp 2)),
         (ofString "Chr", (0, .exnStamp 1)),
         (ofString "Bind", (0, .exnStamp 0))])
      primTenv.c := by
  apply nsAll2_alistToNs
  simp [List.forall₂_cons]
  have h := primCtMap_lookup_all
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [typeCtor, listTypeNum, TlistNum] using h6
  · simpa [typeCtor, listTypeNum, TlistNum] using h5
  · simpa [typeCtor, boolTypeNum, TboolNum] using h7
  · simpa [typeCtor, boolTypeNum, TboolNum] using h8
  · simpa [typeCtor, subscriptStamp] using h4
  · simpa [typeCtor, divStamp] using h2
  · simpa [typeCtor, chrStamp] using h3
  · simpa [typeCtor, bindStamp] using h1

private theorem primEnv_typeAllEnv :
    typeAllEnv primCtMap HolFiniteMapExact.empty primEnvValue primTenv := by
  unfold typeAllEnv
  refine ⟨?_, ?_⟩
  · have h := primEnv_ctors_related
    simpa [primEnvValue, alistToNs] using h
  · simpa [primEnvValue, nsEmpty, primTenv] using (nsAll2_nsEmpty
      (r := fun (_ : Ident ModN VarN) (v : Value) (entry : Nat × SemanticT) =>
        TypeV entry.1 primCtMap HolFiniteMapExact.empty v entry.2))

private theorem primState_typeS_empty :
    typeS primCtMap ([] : Store Value)
      (HolFiniteMapExact.empty : HolFiniteMapExact Nat StoreT) := by
  intro loc
  simp [storeLookup, HolFiniteMapExact.empty]

private theorem primCtMap_range_subset :
    (range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
      entry.2.2) primCtMap) : Set Nat) ⊆ (primTypeIds : Set Nat) := by
  intro id hid
  simp only [Set.mem_ofPred_eq, range, composeFun, composeFunRaw] at hid
  rcases hid with ⟨key, hkey⟩
  cases hlook : primCtMap.lookup key with
  | none => simp [hlook] at hkey
  | some entry =>
    rcases entry with ⟨tvs, ts, ti⟩
    simp only [hlook, Option.map_some, Option.some.injEq] at hkey
    subst hkey
    have hm := primCtMap_lookup_mem hlook
    rcases hm with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ |
      ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    all_goals
      simp only [Prod.mk.injEq] at hv
      rcases hv with ⟨_, _, hid⟩
      subst hid
      simp [primTypeIds, primTypeNums, TlistNum, TboolNum, TexnNum]

/-- `THE (prim_sem_env ffi)` with the inhabitedness witness supplied by `ffi`.
    Every HOL type is inhabited; this witness is built from the supplied FFI
    state and the primitive environment. -/
noncomputable def primSemEnvThe {σ : Type} (ffi : HolFfiState σ) :
    State σ × SemEnv Value :=
  letI : Nonempty (State σ × SemEnv Value) :=
    ⟨({ clock := 0, refs := [], ffi := ffi, nextTypeStamp := 0,
         nextExnStamp := 0, evalState := none },
      { v := .bind [] [],
        c := .bind [] [] })⟩
  holThe (Flapjack.PrimTypesHOL.primSemEnv ffi)

/-- Original `prim_type_sound_invariants` (`primSemEnvScript.sml:15`): the
primitive semantic environment satisfies the source type-soundness invariant
for every type-identifier set disjoint from the primitive list, boolean and
exception type numbers, and its constructor-map type identifiers lie in
`prim_type_ids`. HOL leaves the FFI state as a free variable sharing its type
variable with the semantic state; Lean binds `typeIds`, `semSt`, `primEnv` and
then `ffi` with one shared `{σ : Type}`. `THE (prim_sem_env ffi)` is the
reviewed `primSemEnvThe` rendering of `holThe` with an inhabitedness witness
built from `ffi`; HOL's `FEMPTY` is `HolFiniteMapExact.empty`, `(SND o SND)`
is `fun entry => entry.2.2`, `FRANGE`/`o_f` are `range`/`composeFun`, and
`prim_type_ids` is `primTypeIds`. HOL's `DISJOINT` over predicate sets is the
reviewed `disjointTypeIds` over a membership-list predicate, and the premise is
kept as one conjunction hypothesis. The proof uses the private concrete-map
helper lemmas above; HOL's proof is 53 lines, this port is 178 lines (12 own
plus 166 private-helper lines, about 3.4x) because the concrete primitive
constructor map is built and verified with private lookup, relation and
consistency lemmas. -/
@[hol "cakeml/semantics/proofs/primSemEnvScript.sml"
  "prim_type_sound_invariants"
  (fmap_as_finite_support_existentials := [ctMap])]
theorem primTypeSoundInvariants {σ : Type} (typeIds : Nat → Prop)
    (semSt : State σ) (primEnv : SemEnv Value) (ffi : HolFfiState σ) :
    (semSt, primEnv) = primSemEnvThe ffi ∧
      disjointTypeIds typeIds (fun id => id ∈ [TlistNum, TboolNum, TexnNum]) →
    ∃ ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent),
      typeSoundInvariant semSt primEnv ctMap HolFiniteMapExact.empty typeIds primTenv ∧
      (range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
        entry.2.2) ctMap) : Set Nat) ⊆ (primTypeIds : Set Nat) := by
  intro h
  obtain ⟨heq, hdisj⟩ := h
  unfold primSemEnvThe at heq
  rw [primSemEnvEq] at heq
  simp only [holThe] at heq
  rcases heq with ⟨rfl, rfl⟩
  refine ⟨primCtMap, ?_, primCtMap_range_subset⟩
  unfold typeSoundInvariant
  refine ⟨primTenv_ok, primCtMap_good, ?_, ?_, ?_⟩
  · exact primCtMap_consistent typeIds _ rfl rfl hdisj
  · simpa [primEnvValue] using primEnv_typeAllEnv
  · exact primState_typeS_empty

/-- Canonical finite-map existential witness for the `prim_type_sound_invariants`
constructor-map witness. -/
theorem holFmapAsFiniteSupportExistentialWitness_primTypeSoundInvariants_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMap)).lookup = ctMap.lookup ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMap)).finiteSupport =
      ctMap.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMap) = ctMap := by
  cases ctMap
  exact ⟨rfl, rfl, rfl⟩

end Flapjack.PrimSemEnv
