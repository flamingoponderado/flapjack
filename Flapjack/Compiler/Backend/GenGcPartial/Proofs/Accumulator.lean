module

public import Flapjack.Compiler.Backend.GenGcPartial

@[expose] public section

/-! Accumulator factoring for partial generational collection. -/
namespace Flapjack.Compiler.Backend.GenGcPartial

/-- Flapjack infrastructure: root moves commute with arbitrary updates to
the two remembered-reference fields. -/
theorem gcMove_withReferenceFields {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) (refs1 refs2 : List (HeapElement α β)) :
    gcMove conf { state with r1 := refs1, r2 := refs2 } root =
      let (root1, state1) := gcMove conf state root
      (root1, { state1 with r1 := refs1, r2 := refs2 }) := by
  cases root with
  | data value => simp [gcMove]
  | pointer ptr value =>
    by_cases outside : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
    · simp [gcMove, outside]
    · cases found : heapLookup ptr state.heap with
      | none => simp [gcMove, outside, found]
      | some element => cases element <;> simp [gcMove, outside, found]

/-- Flapjack infrastructure: root-list moves commute with remembered-reference
updates. -/
theorem gcMoveList_withReferenceFields {α β : Type} (conf : Config β)
    (state : GcState α β) (roots : List (HeapAddress α))
    (refs1 refs2 : List (HeapElement α β)) :
    gcMoveList conf { state with r1 := refs1, r2 := refs2 } roots =
      let (roots1, state1) := gcMoveList conf state roots
      (roots1, { state1 with r1 := refs1, r2 := refs2 }) := by
  induction roots generalizing state with
  | nil => rfl
  | cons root roots ih =>
    simp only [gcMoveList, gcMove_withReferenceFields]
    generalize h : gcMove conf state root = result
    obtain ⟨root1, state1⟩ := result
    simp only
    rw [ih state1]

/-- Flapjack infrastructure: copied-data scanning commutes with arbitrary
updates to the remembered-reference fields. -/
theorem gcMoveData_withReferenceFields {α β : Type} (conf : Config β) (state : GcState α β) :
    ∀ refs1 refs2 : List (HeapElement α β),
      gcMoveData conf { state with r1 := refs1, r2 := refs2 } =
        { gcMoveData conf state with r1 := refs1, r2 := refs2 } := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty =>
    intro refs1 refs2
    rw [gcMoveData, gcMoveData]
    simp [empty]
  | case2 state head tail heap over =>
    intro refs1 refs2
    rw [gcMoveData, gcMoveData]
    simp [heap, over]
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
    intro refs1 refs2
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status origHeap heap0 =>
      simp only at heap
      subst h2
      have moved := gcMoveList_withReferenceFields conf
        (GcState.mk old h1 (.dataElement roots len payload :: tail) r4 r3 r2 r1 a n status origHeap heap0)
        roots refs1 refs2
      rw [move] at moved
      rw [gcMoveData, gcMoveData]
      simp only [bounded, ↓reduceIte, move, moved]
      dsimp only [flag] at ih
      exact ih refs1 refs2
  | case4 state head tail heap bounded notData =>
    intro refs1 refs2
    cases head with
    | unused len => rw [gcMoveData, gcMoveData]; simp [heap, bounded]
    | forwardPointer ptr value len => rw [gcMoveData, gcMoveData]; simp [heap, bounded]
    | dataElement roots len payload => exact False.elim (notData roots len payload rfl)

/-- Root movement commutes with installing scanned references and clearing the
input reference queue. The local HOL proof has not yet been replayed. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_with_refs'"]
theorem gcMove_withRefsCleared {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) (refs : List (HeapElement α β)) :
    gcMove conf { state with r2 := [], r1 := refs } root =
      let (root1, state1) := gcMove conf state root
      (root1, { state1 with r2 := [], r1 := refs }) :=
  gcMove_withReferenceFields conf state root refs []

/-- Root-list movement commutes with the reference-field update. The local HOL
proof has not yet been replayed. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_with_refs'"]
theorem gcMoveList_withRefsCleared {α β : Type} (conf : Config β) (state : GcState α β)
    (roots : List (HeapAddress α)) (refs : List (HeapElement α β)) :
    gcMoveList conf { state with r2 := [], r1 := refs } roots =
      let (roots1, state1) := gcMoveList conf state roots
      (roots1, { state1 with r2 := [], r1 := refs }) :=
  gcMoveList_withReferenceFields conf state roots refs []

/-- Copied-data scanning commutes with the reference-field update. The local
HOL proof has not yet been replayed. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_with_refs'"]
theorem gcMoveData_withRefsCleared {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) :
    gcMoveData conf { state with r2 := [], r1 := refs } =
      { gcMoveData conf state with r2 := [], r1 := refs } :=
  gcMoveData_withReferenceFields conf state refs []

/-- A successful copied-data scan leaves no pending data objects. The local
HOL proof has not yet been replayed. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_h2"]
theorem gcMoveData_h2 {α β : Type} (conf : Config β) (state : GcState α β)
    (ok : (gcMoveData conf state).ok = true) : (gcMoveData conf state).h2 = [] := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty => rw [gcMoveData]; simp [empty]
  | case2 state head tail heap over => rw [gcMoveData] at ok; simp [heap, over] at ok
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status origHeap heap0 =>
      simp only at heap
      subst h2
      rw [gcMoveData] at ok ⊢
      simp only [bounded, ↓reduceIte, move] at ok ⊢
      exact ih ok
  | case4 state head tail heap bounded notData =>
    cases head with
    | unused len => rw [gcMoveData] at ok; simp [heap, bounded] at ok
    | forwardPointer ptr value len => rw [gcMoveData] at ok; simp [heap, bounded] at ok
    | dataElement roots len payload => exact False.elim (notData roots len payload rfl)

/-- Adding preexisting accumulators commutes with a partial root move. This
stronger unconditional equality is local Flapjack proof infrastructure. -/
theorem gcMove_accumulate {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) (left right : List (HeapElement α β)) :
    gcMove conf { state with h2 := left ++ state.h2, r4 := state.r4 ++ right } root =
      let (root1, state1) := gcMove conf state root
      (root1, { state1 with h2 := left ++ state1.h2, r4 := state1.r4 ++ right }) := by
  cases root with
  | data value => simp [gcMove]
  | pointer ptr value =>
    by_cases outside : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
    · simp [gcMove, outside]
    · cases found : heapLookup ptr state.heap with
      | none => simp [gcMove, outside, found]
      | some element =>
        cases element with
        | unused len => simp [gcMove, outside, found]
        | forwardPointer dest old len => simp [gcMove, outside, found]
        | dataElement xs len payload => simp [gcMove, outside, found, List.append_assoc]

/-- The same factoring commutes with a whole root traversal. -/
theorem gcMoveList_accumulate {α β : Type} (conf : Config β) (state : GcState α β)
    (roots : List (HeapAddress α)) (left right : List (HeapElement α β)) :
    gcMoveList conf { state with h2 := left ++ state.h2, r4 := state.r4 ++ right } roots =
      let (roots1, state1) := gcMoveList conf state roots
      (roots1, { state1 with h2 := left ++ state1.h2, r4 := state1.r4 ++ right }) := by
  induction roots generalizing state with
  | nil => rfl
  | cons root roots ih =>
    simp only [gcMoveList, gcMove_accumulate]
    generalize h : gcMove conf state root = result
    rcases result with ⟨root1, state1⟩
    simp only
    rw [ih state1]

/-- Adding preexisting accumulators commutes with scanning a reference list.
This unconditional equality is local Flapjack proof infrastructure. -/
theorem gcMoveRefList_accumulate {α β γ : Type} (conf : Config γ) (state : GcState α γ)
    (refs : List (HeapElement α β)) (left right : List (HeapElement α γ)) :
    gcMoveRefList conf { state with h2 := left ++ state.h2, r4 := state.r4 ++ right } refs =
      let (refs1, state1) := gcMoveRefList conf state refs
      (refs1, { state1 with h2 := left ++ state1.h2, r4 := state1.r4 ++ right }) := by
  induction refs generalizing state with
  | nil => rfl
  | cons head refs ih =>
    cases head with
    | unused len => rfl
    | forwardPointer ptr value len => rfl
    | dataElement roots len payload =>
      simp only [gcMoveRefList, gcMoveList_accumulate]
      generalize run : gcMoveList conf state roots = result
      obtain ⟨roots1, state1⟩ := result
      simp only
      rw [ih state1]

/-- Partial root moves leave the reference accumulator unchanged. -/
theorem gcMove_r4 {α β : Type} (conf : Config β) (state : GcState α β) (root : HeapAddress α) :
    (gcMove conf state root).2.r4 = state.r4 := by
  cases root with
  | data value => rfl
  | pointer ptr value =>
    by_cases outside : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
    · simp [gcMove, outside]
    · cases found : heapLookup ptr state.heap with
      | none => simp [gcMove, outside, found]
      | some element => cases element <;> simp [gcMove, outside, found]

/-- Partial root traversals leave the reference accumulator unchanged. -/
theorem gcMoveList_r4 {α β : Type} (conf : Config β) (state : GcState α β)
    (roots : List (HeapAddress α)) : (gcMoveList conf state roots).2.r4 = state.r4 := by
  induction roots generalizing state with
  | nil => rfl
  | cons root roots ih =>
    simp only [gcMoveList]
    generalize run : gcMove conf state root = result
    obtain ⟨root1, state1⟩ := result
    have head := gcMove_r4 conf state root
    rw [run] at head
    exact (ih state1).trans head

/-- Flapjack infrastructure: a root move does not change scanned references. -/
theorem gcMove_r1 {α β : Type} (conf : Config β) (state : GcState α β) (root : HeapAddress α) :
    (gcMove conf state root).2.r1 = state.r1 := by
  cases root with
  | data value => rfl
  | pointer ptr value =>
    by_cases outside : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
    · simp [gcMove, outside]
    · cases found : heapLookup ptr state.heap with
      | none => simp [gcMove, outside, found]
      | some element => cases element <;> simp [gcMove, outside, found]

/-- Flapjack infrastructure: root traversal does not change scanned references. -/
theorem gcMoveList_r1 {α β : Type} (conf : Config β) (state : GcState α β)
    (roots : List (HeapAddress α)) : (gcMoveList conf state roots).2.r1 = state.r1 := by
  induction roots generalizing state with
  | nil => rfl
  | cons root roots ih =>
    simp only [gcMoveList]
    generalize run : gcMove conf state root = result
    obtain ⟨root1, state1⟩ := result
    have head := gcMove_r1 conf state root
    rw [run] at head
    exact (ih state1).trans head

/-- HOL `gc_move_list_r1` ([local]): a successful root-list move preserves r1.
Length note: HOL is 11 lines; Lean is 6 lines plus 21 lines of untagged helper
proofs (2 declarations, including gcMoveList_r1) = 27 lines (about 2.5x,
disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_r1"]
theorem gcMoveList_r1_run {α β : Type} (s0 : GcState α β) (xs : List (HeapAddress α))
    (ys : List (HeapAddress α)) (s1 : GcState α β) (conf : Config β)
    (run : gcMoveList conf s0 xs = (ys, s1)) : s1.r1 = s0.r1 := by
  have h := gcMoveList_r1 conf s0 xs
  rw [run] at h
  exact h

/-- Copied-data scanning leaves scanned references unchanged. The local HOL
proof has not yet been replayed. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_r1" 1137]
theorem gcMoveData_r1 {α β : Type} (conf : Config β) (state : GcState α β) :
    (gcMoveData conf state).r1 = state.r1 := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty => rw [gcMoveData]; simp [empty]
  | case2 state head tail heap over => rw [gcMoveData]; simp [heap, over]
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status origHeap heap0 =>
      simp only at heap
      subst h2
      rw [gcMoveData]
      simp only [bounded, ↓reduceIte, move]
      dsimp only [flag] at ih
      have same := gcMoveList_r1 conf
        (GcState.mk old h1 (.dataElement roots len payload :: tail) r4 r3 r2 r1 a n status origHeap heap0) roots
      rw [move] at same
      exact ih.trans same
  | case4 state head tail heap bounded notData =>
    cases head with
    | unused len => rw [gcMoveData]; simp [heap, bounded]
    | forwardPointer ptr value len => rw [gcMoveData]; simp [heap, bounded]
    | dataElement roots len payload => exact False.elim (notData roots len payload rfl)

/-- HOL `gc_move_data_r1` ([local], source line 796): overwriting `r1` before
a data scan returns the supplied reference list. Length note: HOL is 13 lines
(796-808); Lean is 4 lines plus the 23-line `gcMoveData_r1` proof (27 lines,
about 2.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_r1" 796]
theorem gcMoveData_r1_withRefs {α β : Type} (refs : List (HeapElement α β))
    (state : GcState α β) (conf : Config β) :
    (gcMoveData conf { state with r1 := refs }).r1 = refs := by
  simpa using gcMoveData_r1 conf { state with r1 := refs }

/-- HOL `gc_move_data_r1` ([local], source line 884): a data scan started
from an `r1`-overwritten state keeps that `r1` in its result. Length note: HOL
is 17 lines (884-900); Lean is 6 lines plus the 4-line 796 wrapper and the
23-line `gcMoveData_r1` proof (33 lines, about 1.9x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_r1" 884]
theorem gcMoveData_r1_run {α β : Type} (conf : Config β) (state' : GcState α β)
    (refs' : List (HeapElement α β)) (state1 : GcState α β)
    (run : gcMoveData conf { state' with r1 := refs' } = state1) :
    state1.r1 = refs' := by
  rw [← run]
  exact gcMoveData_r1_withRefs refs' state' conf

/-- Moving one root leaves the generation segments and reference lists
unchanged. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_IMP"]
theorem gcMove_IMP {α β : Type} (conf : Config β) (state : GcState α β)
    (root root1 : HeapAddress α) (state1 : GcState α β)
    (run : gcMove conf state root = (root1, state1)) :
    state1.old = state.old ∧ state1.h1 = state.h1 ∧ state1.r4 = state.r4 ∧
      state1.r3 = state.r3 ∧ state1.r2 = state.r2 ∧ state1.r1 = state.r1 := by
  cases root with
  | data value =>
    simp only [gcMove, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    simp
  | pointer ptr value =>
    simp only [gcMove] at run
    split at run
    · simp only [Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      simp
    · split at run
      · simp only [Prod.mk.injEq] at run
        obtain ⟨_, rfl⟩ := run
        simp
      · simp only [Prod.mk.injEq] at run
        obtain ⟨_, rfl⟩ := run
        simp
      · simp only [Prod.mk.injEq] at run
        obtain ⟨_, rfl⟩ := run
        simp

/-- Moving a root list preserves its length and leaves the generation
segments and reference lists unchanged. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_IMP"]
theorem gcMoveList_IMP {α β : Type}
    (roots roots1 : List (HeapAddress α)) (state state1 : GcState α β) (conf : Config β)
    (run : gcMoveList conf state roots = (roots1, state1)) :
    roots.length = roots1.length ∧ state1.old = state.old ∧ state1.h1 = state.h1 ∧
      state1.r4 = state.r4 ∧ state1.r3 = state.r3 ∧ state1.r2 = state.r2 ∧
      state1.r1 = state.r1 := by
  induction roots generalizing state roots1 state1 with
  | nil =>
    simp only [gcMoveList, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    simp
  | cons root roots ih =>
    simp only [gcMoveList] at run
    generalize headRun : gcMove conf state root = result at run
    obtain ⟨rootMid, middle⟩ := result
    generalize tailRun : gcMoveList conf middle roots = result at run
    obtain ⟨tail, final⟩ := result
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have head := gcMove_IMP conf state root rootMid middle headRun
    have tailImp := ih (state := middle) (roots1 := tail) (state1 := final) tailRun
    simp only [List.length_cons]
    simp [head, tailImp]

/-- Scanning copied data leaves the generation segments and reference lists
unchanged. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_IMP"]
theorem gcMoveData_IMP {α β : Type} (conf : Config β) (state state1 : GcState α β)
    (run : gcMoveData conf state = state1) :
    state1.old = state.old ∧ state1.r1 = state.r1 ∧ state1.r2 = state.r2 ∧
      state1.r3 = state.r3 ∧ state1.r4 = state.r4 := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty =>
    unfold gcMoveData at run
    simp only [empty] at run
    rw [← run]
    simp
  | case2 state head tail heap over =>
    unfold gcMoveData at run
    simp only [heap, over, ↓reduceIte] at run
    rw [← run]
    simp
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status origHeap heap0 =>
      simp only at heap
      subst h2
      unfold gcMoveData at run
      simp only [bounded, ↓reduceIte, move] at run
      have listImp := gcMoveList_IMP roots roots1
        (GcState.mk old h1 (.dataElement roots len payload :: tail) r4 r3 r2 r1 a n status
          origHeap heap0) middle conf move
      have step := ih run
      simp [step, listImp]
  | case4 state head tail heap bounded notData =>
    cases head with
    | unused len =>
      unfold gcMoveData at run
      simp only [heap, bounded, ↓reduceIte] at run
      rw [← run]
      simp
    | forwardPointer ptr value len =>
      unfold gcMoveData at run
      simp only [heap, bounded, ↓reduceIte] at run
      rw [← run]
      simp
    | dataElement roots len payload => exact False.elim (notData roots len payload rfl)

end Flapjack.Compiler.Backend.GenGcPartial
