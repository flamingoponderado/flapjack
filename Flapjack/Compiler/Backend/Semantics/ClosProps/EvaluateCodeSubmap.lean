module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.SubmapRel
public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateExact
public import Flapjack.Compiler.Backend.Semantics.ClosProps.AdjustOracle
import Flapjack.Compiler.Backend.Semantics.ClosSem.CodeExtensionEvaluate
@[expose] public section

/-! Evaluation under finite-map code extension. -/
namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack Flapjack.Compiler.Backend.ClosSem Flapjack.SemanticPrimitivesProps

namespace EvaluateCodeSubmapPort
/-- The closure state uses the canonical finite-map representation. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ state : StateBroad C F, (State.ofBroad state).toBroad = state) ∧
      (∀ state : State C F, State.ofBroad state.toBroad = state) :=
  ClosSem.holFmapAsFiniteSupportWitness
end EvaluateCodeSubmapPort

/-- Evaluation and application preserve non-type-error results under a safe code extension. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "evaluate_code_SUBMAP"
  (fmap_as_finite_support := [refs, code])]
theorem evaluate_codeSubmap {C F A B : Type} [Nonempty A] [Nonempty B] :
    (∀ (p : List ClosLang.Exp × List Value × State C F) x y z1 r s1 (_s2 : A) z2,
      p = (x, y, z1) ∧ evaluate x y z1 = (r, s1) ∧
      r ≠ .err (.abort .typeError) ∧ CodeExtension z1 z2 →
      ∃ s2, evaluate x y z2 = (r, s2) ∧ CodeExtension s1 s2) ∧
    (∀ w x y (z1 : State C F) r s1 (_s2 : B) z2,
      evaluateApp w x y z1 = (r, s1) ∧
      r ≠ .err (.abort .typeError) ∧ CodeExtension z1 z2 →
      ∃ s2, evaluateApp w x y z2 = (r, s2) ∧ CodeExtension s1 s2) := by
  constructor
  · intro p x y z1 r s1 unused z2 h
    exact (evaluate_codeExtension (C := C) (F := F)).1 x z1 y z2 r s1 h.2.1 h.2.2.1 h.2.2.2
  · intro w x y z1 r s1 unused z2 h
    exact (evaluate_codeExtension (C := C) (F := F)).2 (z1.clock + 1)
      w x y z1 z2 r s1 (by omega) h.1 h.2.1 h.2.2
def maptoBroadlookup {κ β : Type} (code : HolFiniteMapExact κ (Nat × β)) :
    κ → Option (Nat × β) :=
  code.lookup

def mapofBroad {κ β : Type} (lookup : κ → Option (Nat × β))
    (support : ∃ keys : List κ, ∀ key, lookup key ≠ none → key ∈ keys) :
    HolFiniteMapExact κ (Nat × β) :=
  ⟨lookup, support⟩

/-- The source code map has the canonical lookup/support roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_findCode_submap_code1 {κ β : Type}
    (code1 : HolFiniteMapExact κ (Nat × β)) :
    mapofBroad (maptoBroadlookup code1) code1.finiteSupport = code1 := by
  cases code1
  rfl

/-- Original `find_code_SUBMAP`: growing a code map by submap keeps every
    successful code lookup. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "find_code_SUBMAP"
  (fmap_as_finite_support_parameters := [code1])]
theorem findCode_submap {κ α β : Type} (location : κ) (args : List α)
    (code1 : HolFiniteMapExact κ (Nat × β)) {p : List α × β}
    (code2 : HolFiniteMapExact κ (Nat × β))
    (found : findCode location args code1 = some p) (sub : code1.submap code2) :
    findCode location args code2 = some p := by
  cases entry : code1.lookup location with
  | none => simp [findCode, entry] at found
  | some pair =>
    have entry2 : code2.lookup location = some pair := sub location pair entry
    simp [findCode, entry, entry2] at found ⊢
    exact found

/-- Original `find_code_SUBMAP_rel`: a code lookup in the source state succeeds
    unchanged in the target state of a safe code extension. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "find_code_SUBMAP_rel"
  (fmap_as_finite_support := [refs, code])]
theorem findCode_codeExtension {C F : Type} (location : Nat) (args : List ClosLang.Exp)
    (z1 z2 : State C F) {p : List ClosLang.Exp × ClosLang.Exp}
    (found : findCode location args z1.code = some p) (rel : CodeExtension z1 z2) :
    findCode location args z2.code = some p :=
  findCode_submap location args z1.code z2.code found rel.2.1

/-- Original `SUBMAP_rel_EX`: a safe code extension exposes a code map that the
    source state is a submap of, with everything else unchanged. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "SUBMAP_rel_EX"
  (fmap_as_finite_support := [refs, code])]
theorem codeExtension_exists_code {C F : Type} (z1 z2 : State C F)
    (rel : CodeExtension z1 z2) :
    ∃ code, z2 = { z1 with code := code } ∧ z1.code.submap code :=
  ⟨z2.code, rel.1, rel.2.1⟩

end Flapjack.Compiler.Backend.ClosProps

namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack Flapjack.Compiler.Backend.ClosSem Flapjack.SemanticPrimitivesProps

private theorem forallEqRefl {A : Type} (xs : List A) : List.Forall₂ Eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

private theorem forallEqEqual {A : Type} {xs ys : List A}
    (h : List.Forall₂ Eq xs ys) : xs = ys := by
  induction h with
  | nil => rfl
  | cons head tail ih =>
    cases head
    simp [ih]

/-- A safe code extension leaves the reference map of the target unchanged. -/
theorem codeExtension_refs {C F : Type} {s t : State C F} (h : CodeExtension s t) :
    t.refs = s.refs := by
  rw [h.1]

/-- A safe code extension leaves the FFI state of the target unchanged. -/
theorem codeExtension_ffi {C F : Type} {s t : State C F} (h : CodeExtension s t) :
    t.ffi = s.ffi := by
  rw [h.1]

/-- A safe code extension leaves the global environment of the target
    unchanged. -/
theorem codeExtension_globals {C F : Type} {s t : State C F} (h : CodeExtension s t) :
    t.globals = s.globals := by
  rw [h.1]

/-- Original `do_app_lemma_simp`'s state component: with value equality and a
    safe code extension, every condition of `simple_state_rel` holds, because
    the extension only grows the code map and keeps every other field. -/
theorem codeExtension_simpleStateRel {C F : Type} :
    simpleStateRel Eq (CodeExtension (C := C) (F := F)) := by
  simp only [simpleStateRel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t ptr ⟨missing, rel⟩
    rw [codeExtension_refs rel] at missing
    exact missing
  · intro bytes t s ptr ⟨found, rel⟩
    rw [codeExtension_refs rel] at found
    exact found
  · intro values t s ptr ⟨found, rel⟩
    rw [codeExtension_refs rel] at found
    exact ⟨values, found, forallEqRefl values⟩
  · intro mode value t s ptr ⟨found, rel⟩
    rw [codeExtension_refs rel] at found
    exact ⟨value, found, rfl⟩
  · intro s t rel
    refine ⟨?_, ?_, ?_⟩
    · rw [codeExtension_ffi rel]
    · intro ptr
      rw [codeExtension_refs rel]
    · rw [codeExtension_globals rel]
      induction s.globals with
      | nil => exact .nil
      | cons a rest ih =>
        exact .cons (by cases a <;> simp [optionRel]) ih
  · intro ffi s t rel
    refine ⟨?_, rel.2.1, rel.2.2⟩
    rw [rel.1]
  · intro bytes s t ptr rel
    refine ⟨?_, rel.2.1, rel.2.2⟩
    rw [rel.1]
  · intro s t ptr xs ys ⟨rel, values⟩
    have equal : xs = ys := forallEqEqual values
    subst ys
    refine ⟨?_, rel.2.1, rel.2.2⟩
    rw [rel.1]
  · intro s t ptr mode v w ⟨rel, equal⟩
    subst w
    refine ⟨?_, rel.2.1, rel.2.2⟩
    rw [rel.1]
  · intro s t xs ys ⟨rel, values⟩
    have equal : xs = ys := by
      induction values with
      | nil => rfl
      | @cons x y xs ys head tail ih =>
        cases x <;> cases y <;> simp_all [optionRel]
    subst ys
    refine ⟨?_, rel.2.1, rel.2.2⟩
    rw [rel.1]

/-- Original `do_app_SUBMAP_Rerr`: a primitive error is unchanged by a safe
    code extension. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "do_app_SUBMAP_Rerr"
  (fmap_as_finite_support := [refs, code])]
theorem doApp_codeExtension_err {C F : Type} (op : ClosLang.Op) (xs : List Value)
    (s1 s2 : State C F) (err : Flapjack.SemanticPrimitivesHOL.ErrorResult Value)
    (run : doApp op xs s1 = .err err) (rel : CodeExtension s1 s2) :
    doApp op xs s2 = .err err := by
  have sim := PrimitiveTotal.simpleValRelDoApp Eq (CodeExtension (C := C) (F := F))
    s1 s2 xs xs op ⟨AdjustOracle.simpleValRelEq, codeExtension_simpleStateRel⟩
    ⟨rel, forallEqRefl xs⟩
  rw [run] at sim
  obtain ⟨err', result, related⟩ := sim
  have same : err = err' := by cases err <;> cases err' <;> simp_all [excRel]
  simpa [← same] using result

/-- Original `do_app_SUBMAP_Rval`: a successful primitive result is unchanged
    and its final states remain related by a safe code extension. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "do_app_SUBMAP_Rval"
  (fmap_as_finite_support := [refs, code])]
theorem doApp_codeExtension_val {C F : Type} (op : ClosLang.Op) (xs : List Value)
    (s1 s2 : State C F) (value : Value) (next : State C F)
    (run : doApp op xs s1 = .val (value, next)) (rel : CodeExtension s1 s2) :
    ∃ target, doApp op xs s2 = .val (value, target) ∧ CodeExtension next target := by
  have sim := PrimitiveTotal.simpleValRelDoApp Eq (CodeExtension (C := C) (F := F))
    s1 s2 xs xs op ⟨AdjustOracle.simpleValRelEq, codeExtension_simpleStateRel⟩
    ⟨rel, forallEqRefl xs⟩
  rw [run] at sim
  obtain ⟨y, target, same, related, result⟩ := sim
  subst y
  exact ⟨target, result, related⟩

end Flapjack.Compiler.Backend.ClosProps
