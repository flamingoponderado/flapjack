module

public import Flapjack.TypeSound.Exp.Sound
public import Flapjack.TypeSysProps.DeclTyping
public import Flapjack.TypeSysProps.DeclTypingTenvOk
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.CtMap
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.Misc.FmapComp
public import Flapjack.Misc.SetCoe
public import Flapjack.EvaluateProps.Declarations
public import Flapjack.SemanticPrimitivesProps.Environment

@[expose] public section

/-! Shared definitions and helper lemmas for source declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.SemanticPrimitivesProps Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants
  Flapjack.EvaluateHOL Flapjack.EvaluateProps

/-- The source declaration-evaluation type-preservation conclusion. -/
def NoCheckSound {σ : Type} (st : State σ) (env : SemEnv Value) (ds : List Dec) : Prop :=
  ∀ (st' : State σ) (r : Result (SemEnv Value) Value)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (tenv : TypeEnv) (tids : TypeIds)
    (tenv' : TypeEnv),
    evaluateDecs st env ds = (st', r) →
    TypeDs false tenv ds tids tenv' →
    typeSoundInvariant st env ctMap tenvS tids tenv →
    ∃ (ctMapImpl : HolFiniteMapExact Stamp
        (List MlString × List SemanticT × TypeIdent)),
      ∃ (tenvSImpl : HolFiniteMapExact Nat StoreT),
      weakCT ctMapImpl ctMap ∧
      (range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
        entry.2.2) ctMapImpl) \
        range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
          entry.2.2) ctMap) ⊆ (tids : Set Nat)) ∧
      storeTypeExtension tenvS tenvSImpl ∧
      match r with
      | .val env' =>
        typeAllEnv ctMapImpl tenvSImpl env' tenv' ∧
        typeSoundInvariant st' (extendDecEnv env' env) ctMapImpl tenvSImpl
          (fun _ => False) (extendDecTenv tenv' tenv)
      | .err (.raise err_v) =>
        TypeV 0 ctMapImpl tenvSImpl err_v Texn ∧
        typeSoundInvariant st' env ctMapImpl tenvSImpl (fun _ => False) tenv
      | .err (.abort .typeError) => False
      | .err (.abort .timeoutError) => True
      | .err (.abort (.ffiError _)) => True

/-- Projected type-identifier range of a constructor map. -/
abbrev ctMapTypeIds (ctMap : HolFiniteMapExact Stamp
    (List MlString × List SemanticT × TypeIdent)) : Set Nat :=
  range (composeFun (fun entry : List MlString × List SemanticT × TypeIdent =>
    entry.2.2) ctMap)

/-- Membership in the projected type-identifier range of a constructor map. -/
theorem memCtMapTypeIds {ctMap : HolFiniteMapExact Stamp
    (List MlString × List SemanticT × TypeIdent)} {id : Nat} :
    id ∈ ctMapTypeIds ctMap ↔
      ∃ stamp tvs ts, ctMap.lookup stamp = some (tvs, ts, id) := by
  simp [ctMapTypeIds, range, composeFun, composeFunRaw, Option.map_eq_some_iff]

/-- A projected range difference against the same map is empty. -/
theorem ctMapTypeIds_diff_self (ctMap : HolFiniteMapExact Stamp
    (List MlString × List SemanticT × TypeIdent)) (tids : TypeIds) :
    (ctMapTypeIds ctMap \ ctMapTypeIds ctMap) ⊆ (tids : Set Nat) := by
  intro id hid
  rw [Set.mem_sdiff] at hid
  exact absurd hid.1 hid.2

/-- A projected-range difference is transitive across an intermediate map. -/
theorem rangeDiff_trans {ctMap0 ctMap1 ctMap2 : HolFiniteMapExact Stamp
    (List MlString × List SemanticT × TypeIdent)} {ids1 ids2 : TypeIds}
    (h1 : (ctMapTypeIds ctMap1 \ ctMapTypeIds ctMap0) ⊆ (ids1 : Set Nat))
    (h2 : (ctMapTypeIds ctMap2 \ ctMapTypeIds ctMap1) ⊆ (ids2 : Set Nat)) :
    (ctMapTypeIds ctMap2 \ ctMapTypeIds ctMap0) ⊆ (unionTypeIds ids1 ids2 : Set Nat) := by
  intro id hid
  rw [Set.mem_sdiff] at hid
  by_cases hmid : id ∈ ctMapTypeIds ctMap1
  · have hmem : id ∈ (ctMapTypeIds ctMap1 \ ctMapTypeIds ctMap0) := ⟨hmid, hid.2⟩
    exact Or.inl (by simpa using h1 hmem)
  · have hmem : id ∈ (ctMapTypeIds ctMap2 \ ctMapTypeIds ctMap1) := ⟨hid.1, hmid⟩
    exact Or.inr (by simpa using h2 hmem)

/-- A subset of the projected range difference transfers consistency from a
union of type identifiers to one operand. -/
theorem consistentCtMap_of_rangeDiff {σ : Type} {st st1 : State σ}
    {ctMap ctMap1 : HolFiniteMapExact Stamp
      (List MlString × List SemanticT × TypeIdent)} {ids1 ids2 : TypeIds}
    (hcons : consistentCtMap st (unionTypeIds ids1 ids2) ctMap)
    (hcons1 : consistentCtMap st1 (fun _ => False) ctMap1)
    (hrange : (ctMapTypeIds ctMap1 \ ctMapTypeIds ctMap) ⊆ (ids1 : Set Nat))
    (hdisj : disjointTypeIds ids1 ids2) :
    consistentCtMap st1 ids2 ctMap1 := by
  refine ⟨?_, hcons1.2⟩
  intro id hid
  rintro ⟨stamp, a, b, hlook⟩
  have hmemNew : id ∈ ctMapTypeIds ctMap1 := by
    rw [memCtMapTypeIds]
    exact ⟨stamp, a, b, hlook⟩
  by_cases hmemOld : id ∈ ctMapTypeIds ctMap
  · rw [memCtMapTypeIds] at hmemOld
    obtain ⟨stamp0, a0, b0, hlook0⟩ := hmemOld
    exact hcons.1 id (Or.inr hid) ⟨stamp0, a0, b0, hlook0⟩
  · have hdiff : id ∈ (ctMapTypeIds ctMap1 \ ctMapTypeIds ctMap) := ⟨hmemNew, hmemOld⟩
    exact hdisj id (by simpa using hrange hdiff) hid

/-- Transferring consistency across states with equal next-stamp counters. -/
theorem consistentCtMap_stamps {σ : Type} {st st' : State σ}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {typeIds : TypeIds}
    (hts : st'.nextTypeStamp = st.nextTypeStamp)
    (hes : st'.nextExnStamp = st.nextExnStamp)
    (h : consistentCtMap st typeIds ctMap) : consistentCtMap st' typeIds ctMap := by
  simp only [consistentCtMap] at h ⊢
  refine ⟨h.1, ?_⟩
  intro cn id
  constructor
  · intro hlook
    rw [hts]
    exact (h.2 cn id).1 hlook
  · intro hlook
    rw [hes]
    exact (h.2 cn id).2 hlook

/-- Weakening whole-environment typing along a map weakening and store extension. -/
theorem typeAllEnv_weaken_ext
    {ctMap ctMapImpl : HolFiniteMapExact Stamp
      (List MlString × List SemanticT × TypeIdent)}
    {tenvS tenvSImpl : HolFiniteMapExact Nat StoreT} {env : SemEnv Value} {tenv : TypeEnv}
    (hweak : weakCT ctMapImpl ctMap) (hext : storeTypeExtension tenvS tenvSImpl)
    (hall : typeAllEnv ctMap tenvS env tenv) : typeAllEnv ctMapImpl tenvSImpl env tenv :=
  typeAllEnv_weakening ctMap tenvS tenv env ctMapImpl tenvSImpl
    ⟨hweak, storeTypeExtension_weakS tenvS tenvSImpl hext, hall⟩

/-- Store typing is preserved by weakening the constructor map alone. -/
theorem typeS_weaken_ct {ctMap ctMapImpl : HolFiniteMapExact Stamp
    (List MlString × List SemanticT × TypeIdent)} {store : Store Value}
    {tenvS : HolFiniteMapExact Nat StoreT}
    (hweak : weakCT ctMapImpl ctMap) (h : typeS ctMap store tenvS) :
    typeS ctMapImpl store tenvS :=
  typeS_weakening ctMap store tenvS ctMapImpl ⟨h, hweak⟩

/-- Mapping related pattern bindings to `tenvAddTvs` entries. -/
theorem forall₂_tenvAddTvs {tvs : Nat}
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

/-- A successful lookup of the empty-map update list has its entry in the list. -/
theorem updateListEq_empty_mem {α β : Type} [DecidableEq α]
    {entries : List (α × β)} {key : α} {value : β}
    (h : ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq entries).lookup key =
      some value) :
    (key, value) ∈ entries := by
  have h' := (HolFiniteMapExact.lookup_updateListEq_some key
    (HolFiniteMapExact.empty : HolFiniteMapExact α β) entries value).mp h
  rcases h' with hrev | ⟨_, hempty⟩
  · exact List.mem_reverse.mp (holALookup_member entries.reverse key value hrev)
  · simp [HolFiniteMapExact.empty] at hempty

/-- A type-definition constructor-map entry carries one of its type identifiers. -/
theorem mem_typeDefToCtMap_id (tenvT : TenvAbbrev) (next : Nat) (tds : TypeDef)
    (ids : List TypeIdent) (stamp : Stamp)
    (x : List MlString × List SemanticT × TypeIdent)
    (hmem : (stamp, x) ∈ typeDefToCtMap tenvT next tds ids) : x.2.2 ∈ ids := by
  induction tds generalizing next ids with
  | nil =>
    cases ids with
    | nil =>
      simp [typeDefToCtMap] at hmem
    | cons _ _ =>
      simp [typeDefToCtMap] at hmem
  | cons entry rest ih =>
    rcases entry with ⟨tvs, fst, ctors⟩
    cases ids with
    | nil =>
      simp [typeDefToCtMap] at hmem
    | cons id ids =>
      simp only [typeDefToCtMap, List.mem_append] at hmem
      rcases hmem with earlier | later
      · exact List.mem_cons_of_mem id (ih (next + 1) ids earlier)
      · obtain ⟨entry, _, hpair⟩ := List.mem_map.mp (List.mem_reverse.mp later)
        obtain ⟨cn, ts⟩ := entry
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨_, rfl⟩ := hpair
        simp

/-- Extending an environment with an empty namespace changes nothing. -/
theorem extendDecEnv_empty_left (env : SemEnv Value) :
    extendDecEnv ⟨nsEmpty, nsEmpty⟩ env = env := by
  cases env with
  | mk values constructors =>
    cases values
    cases constructors
    rfl

/-- The empty environment extends an environment on the left unchanged. -/
theorem extendDecEnv_empty_right (env : SemEnv Value) :
    extendDecEnv env ⟨nsEmpty, nsEmpty⟩ = env := by
  cases env with
  | mk values constructors =>
    simp [extendDecEnv, nsAppend_nsEmpty]

end Flapjack.TypeSound
