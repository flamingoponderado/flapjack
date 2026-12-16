module

public import Flapjack.TypeSystemHOL.Declarations
public import Flapjack.SemanticPrimitivesHOL

@[expose] public section

/-!
# The constructor map of a list of type definitions

Counterpart of `typeSysPropsScript.sml`'s `type_def_to_ctMap`: each type
definition contributes its constructors at the next stamp, and the results are
paired with the type identifiers that were assigned to the definitions.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL

/-- Original `type_def_to_ctMap_def`. HOL's two clauses cover only the
equal-length case; Lean completes the definition with `[]` on the other inputs,
which no source theorem observes (they all assume `LENGTH tds = LENGTH ids`). -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_def_to_ctMap_def"]
def typeDefToCtMap (tenvT : TenvAbbrev) :
    Nat → TypeDef → List TypeIdent →
      List (Stamp × (List TvarN × List SemanticT × TypeIdent))
  | _, [], [] => []
  | next, (tvs, _, ctors) :: tds, id :: ids =>
    typeDefToCtMap tenvT (next + 1) tds ids ++
      ((ctors.map fun (cn, ts) =>
        (.typeStamp cn next, (tvs, ts.map (typeNameSubst tenvT), id))).reverse)
  | _, _, _ => []

/-- Original `mem_type_def_to_ctMap`: every stamp in the map is a type stamp
whose index lies in the range the definitions were assigned. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "mem_type_def_to_ctMap"]
theorem mem_typeDefToCtMap (tenvT : TenvAbbrev) (next : Nat) (tds : TypeDef)
    (ids : List TypeIdent) (stamp : Stamp)
    (x : List TvarN × List SemanticT × TypeIdent) :
    (stamp, x) ∈ typeDefToCtMap tenvT next tds ids → tds.length = ids.length →
      ∃ cn i, stamp = .typeStamp cn i ∧ next ≤ i ∧ i < next + tds.length := by
  revert stamp x
  refine typeDefToCtMap.induct (motive := fun next tds ids =>
    ∀ (stamp : Stamp) (x : List TvarN × List SemanticT × TypeIdent),
      (stamp, x) ∈ typeDefToCtMap tenvT next tds ids → tds.length = ids.length →
        ∃ cn i, stamp = .typeStamp cn i ∧ next ≤ i ∧ i < next + tds.length) ?_ ?_ ?_
    next tds ids
  · intro next stamp x member length
    unfold typeDefToCtMap at member
    cases member
  · intro next tvs fst ctors tds id ids ih stamp x member length
    unfold typeDefToCtMap at member
    have lengths : tds.length = ids.length := by
      simpa using length
    rcases List.mem_append.1 member with earlier | later
    · obtain ⟨cn, i, hstamp, hge, hlt⟩ := ih stamp x earlier lengths
      refine ⟨cn, i, hstamp, by omega, ?_⟩
      simp only [List.length_cons]
      omega
    · obtain ⟨entry, hentry, hpair⟩ := List.mem_map.1 (List.mem_reverse.1 later)
      obtain ⟨cn, ts⟩ := entry
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      refine ⟨cn, next, rfl, by omega, ?_⟩
      simp only [List.length_cons]
      omega
  · intro t next ids hnil hcons stamp x member length
    cases t with
    | nil =>
      cases ids with
      | nil => exact (hnil rfl rfl).elim
      | cons id ids => simp at length
    | cons entry rest =>
      obtain ⟨tvs, fst, ctors⟩ := entry
      cases ids with
      | nil => simp at length
      | cons id ids => exact (hcons tvs fst ctors rest id ids rfl rfl).elim

/-- A successful lookup means the pair occurs in the list. -/
private theorem memOfLookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {b : β}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 h
  simp

/-- Original `type_def_to_ctMap_mem`: a value found in the constructor map
carries the type identifier of the definition that produced it. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_def_to_ctMap_mem"]
theorem typeDefToCtMap_mem (tenvT : TenvAbbrev) (next : Nat) (tds : TypeDef)
    (ids : List TypeIdent) (k : Stamp)
    (x : List TvarN × List SemanticT × TypeIdent) :
    (h : (typeDefToCtMap tenvT next tds ids).lookup k = some x ∧
      tds.length = ids.length) →
      x.2.2 ∈ ids := by
  intro h
  obtain ⟨lookup, length⟩ := h
  revert length
  revert k x
  refine typeDefToCtMap.induct (motive := fun next tds ids =>
    ∀ (k : Stamp) (x : List TvarN × List SemanticT × TypeIdent),
      (typeDefToCtMap tenvT next tds ids).lookup k = some x → tds.length = ids.length →
        x.2.2 ∈ ids) ?_ ?_ ?_ next tds ids
  · intro next k x lookup length
    unfold typeDefToCtMap at lookup
    simp at lookup
  · intro next tvs fst ctors tds id ids ih k x lookup length
    unfold typeDefToCtMap at lookup
    rw [List.lookup_append] at lookup
    have lengths : tds.length = ids.length := by simpa using length
    cases hrec : (typeDefToCtMap tenvT (next + 1) tds ids).lookup k with
    | some y =>
      simp only [hrec, Option.or] at lookup
      obtain rfl := Option.some.inj lookup
      exact List.mem_cons_of_mem id (ih k y hrec lengths)
    | none =>
      simp only [hrec, Option.or] at lookup
      obtain ⟨entry, _, hpair⟩ :=
        List.mem_map.1 (List.mem_reverse.1 (memOfLookup lookup))
      obtain ⟨cn, ts⟩ := entry
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨_, rfl⟩ := hpair
      simp
  · intro t next ids hnil hcons k x lookup length
    cases t with
    | nil =>
      cases ids with
      | nil =>
        unfold typeDefToCtMap at lookup
        simp at lookup
      | cons id ids => simp at length
    | cons entry rest =>
      obtain ⟨tvs, fst, ctors⟩ := entry
      cases ids with
      | nil => simp at length
      | cons id ids => exact (hcons tvs fst ctors rest id ids rfl rfl).elim

/-- Original `all_distinct_map_fst_lemma` (`typeSysPropsScript.sml`,
    source-local): pairing every first component with a fixed value keeps the
    first components distinct. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "all_distinct_map_fst_lemma"]
theorem allDistinctMapFst_lemma {α β : Type} (l : List (α × β)) (v : β)
    (h : (l.map Prod.fst).Nodup) : (l.map (fun p : α × β => (p.1, v))).Nodup := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
    have hfst : q.1 = p.1 := by
      simpa using congrArg Prod.fst hqeq
    exact h.1 (List.mem_map.mpr ⟨q, hq, hfst⟩)

end Flapjack.TypeSysProps
