module

public import Flapjack.Compiler.Backend.GenGcPartial
public import Flapjack.Compiler.Backend.GcShared.ForwardPtr
public import Flapjack.Compiler.Backend.GcShared.Slice

@[expose] public section

/-! Forwarding invariants for the partial generational collector. -/
namespace Flapjack.Compiler.Backend.GenGcPartial
open Flapjack Flapjack.Compiler.Backend

/-- Forwarding preserves the heap's word length even when it reports failure. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_forward_ptr_heap_length"]
theorem gcForwardPtr_heapLength {α β : Type} (offset : Nat) (heap : List (HeapElement α β))
    (address : Nat) (value : α) (ok : Bool) (result : List (HeapElement α β)) (ok' : Bool)
    (run : gcForwardPtr offset heap address value ok = (result, ok')) :
    heapLength heap = heapLength result := by
  induction heap generalizing offset result ok' with
  | nil => simp [gcForwardPtr, Prod.mk.injEq] at run; obtain ⟨rfl, _⟩ := run; rfl
  | cons head tail ih =>
    simp only [gcForwardPtr] at run
    split at run
    · simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      simp only [heapLength, List.map_cons, List.sum_cons]
      cases head <;> simp [elLength]
    · split at run
      · simp only [Prod.mk.injEq] at run
        obtain ⟨rfl, _⟩ := run
        rfl
      · cases next : gcForwardPtr (offset - elLength head) tail address value ok with
        | mk resultTail status =>
          simp only [next, Prod.mk.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          have equal := ih _ resultTail status next
          simp only [heapLength, List.map_cons, List.sum_cons] at equal ⊢
          rw [equal]

/-- A partial root move preserves the original heap's word length. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_heap_length"]
theorem gcMove_heapLength {α β : Type} (conf : Config β) (state state1 : GcState α β)
    (root root1 : HeapAddress α) (run : gcMove conf state root = (root1, state1)) :
    heapLength state.heap = heapLength state1.heap := by
  cases root with
  | data value => simp [gcMove, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
  | pointer ptr value =>
    by_cases outside : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
    · simp [gcMove, outside, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
    · cases found : heapLookup ptr state.heap with
      | none => simp [gcMove, outside, found, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
      | some element =>
        cases element with
        | unused len => simp [gcMove, outside, found, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
        | forwardPointer dest old len => simp [gcMove, outside, found, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
        | dataElement roots len payload =>
          cases forward : gcForwardPtr ptr state.heap state.a value
              ((state.ok && decide (ptr < heapLength state.heap)) && decide (len + 1 ≤ state.n) && !(conf.isRef payload)) with
          | mk newHeap status =>
            simp only [gcMove, outside, ↓reduceIte, found, forward, Prod.mk.injEq] at run
            obtain ⟨_, rfl⟩ := run
            exact gcForwardPtr_heapLength ptr state.heap state.a value _ newHeap status forward

/-- Traversing roots preserves the heap's word length, including failure. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_heap_length"]
theorem gcMoveList_heapLength {α β : Type} (roots roots1 : List (HeapAddress α))
    (conf : Config β) (state state1 : GcState α β)
    (run : gcMoveList conf state roots = (roots1, state1)) :
    heapLength state.heap = heapLength state1.heap := by
  induction roots generalizing state roots1 state1 with
  | nil => simp [gcMoveList, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
  | cons root roots ih =>
    simp only [gcMoveList] at run
    generalize headRun : gcMove conf state root = result at run
    obtain ⟨rootMid, middle⟩ := result
    generalize tailRun : gcMoveList conf middle roots = result at run
    obtain ⟨tail, final⟩ := result
    simp only [Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact (gcMove_heapLength conf state middle root rootMid headRun).trans
      (ih (state := middle) (roots1 := tail) (state1 := final) tailRun)

/-- Reference-object traversal preserves the heap's word length. The local HOL
proof has not yet been replayed. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_ref_list_heap_length" 1123]
theorem gcMoveRefList_heapLength {α β γ : Type}
    (refs refs1 : List (HeapElement α β)) (state state1 : GcState α γ)
    (conf : Config γ)
    (run : gcMoveRefList conf state refs = (refs1, state1)) :
    heapLength state.heap = heapLength state1.heap := by
  induction refs generalizing state refs1 state1 with
  | nil => simp [gcMoveRefList, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
  | cons head tail ih =>
    cases head with
    | unused len => simp [gcMoveRefList, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
    | forwardPointer ptr value len => simp [gcMoveRefList, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; rfl
    | dataElement roots len payload =>
      simp only [gcMoveRefList] at run
      generalize headRun : gcMoveList conf state roots = result at run
      obtain ⟨roots1, middle⟩ := result
      generalize tailRun : gcMoveRefList conf middle tail = result at run
      obtain ⟨tail1, final⟩ := result
      simp only [Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      exact (gcMoveList_heapLength roots roots1 conf state middle headRun).trans
        (ih (state := middle) (refs1 := tail1) (state1 := final) tailRun)

/-- HOL `gc_move_ref_list_heap_length` (source line 643): the duplicate
declaration with the same explicit binder order `h x state state'` and free
`conf`. Length note: HOL is 12 lines (643-654); Lean is a 6-line wrapper plus
the 21-line 1123 proof (27 lines, about 2.3x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_ref_list_heap_length" 643]
theorem gcMoveRefList_heapLength_643 {α β γ : Type}
    (refs refs1 : List (HeapElement α β)) (state state1 : GcState α γ)
    (conf : Config γ)
    (run : gcMoveRefList conf state refs = (refs1, state1)) :
    heapLength state.heap = heapLength state1.heap :=
  gcMoveRefList_heapLength refs refs1 state state1 conf run

/-- Traversing roots preserves the number of roots, including failure. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_length"]
theorem gcMoveList_length {α β : Type} (roots roots1 : List (HeapAddress α))
    (conf : Config β) (state state1 : GcState α β)
    (run : gcMoveList conf state roots = (roots1, state1)) :
    roots1.length = roots.length := by
  induction roots generalizing state roots1 state1 with
  | nil =>
    simp only [gcMoveList, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    rfl
  | cons root roots ih =>
    simp only [gcMoveList] at run
    generalize headRun : gcMove conf state root = result at run
    obtain ⟨rootMid, middle⟩ := result
    generalize tailRun : gcMoveList conf middle roots = result at run
    obtain ⟨tail, final⟩ := result
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    have tailEq : tail.length = roots.length :=
      ih (state := middle) (roots1 := tail) (state1 := final) tailRun
    simp only [List.length_cons]
    rw [tailEq]

/-- Traversing references preserves the number of heap elements, including
failure. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_ref_list_length"]
theorem gcMoveRefList_length {α β γ : Type} (conf : Config γ)
    (refs refs1 : List (HeapElement α β)) (state state1 : GcState α γ)
    (run : gcMoveRefList conf state refs = (refs1, state1)) :
    refs1.length = refs.length := by
  induction refs generalizing state refs1 state1 with
  | nil =>
    simp only [gcMoveRefList, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    rfl
  | cons head tail ih =>
    cases head with
    | unused len =>
      simp only [gcMoveRefList, Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      rfl
    | forwardPointer ptr value len =>
      simp only [gcMoveRefList, Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      rfl
    | dataElement roots len payload =>
      simp only [gcMoveRefList] at run
      generalize headRun : gcMoveList conf state roots = result at run
      obtain ⟨rootsMid, middle⟩ := result
      generalize tailRun : gcMoveRefList conf middle tail = result at run
      obtain ⟨tail1, final⟩ := result
      simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      have tailEq : tail1.length = tail.length :=
        ih (state := middle) (refs1 := tail1) (state1 := final) tailRun
      simp only [List.length_cons]
      rw [tailEq]

/-- Traversing references preserves the reference list's total word length,
including failure. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_ref_list_heap_length'"]
theorem gcMoveRefList_heapLength' {α β γ : Type} (conf : Config γ)
    (refs refs1 : List (HeapElement α β)) (state state1 : GcState α γ)
    (run : gcMoveRefList conf state refs = (refs1, state1)) :
    heapLength refs1 = heapLength refs := by
  induction refs generalizing state refs1 state1 with
  | nil =>
    simp only [gcMoveRefList, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    rfl
  | cons head tail ih =>
    cases head with
    | unused len =>
      simp only [gcMoveRefList, Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      rfl
    | forwardPointer ptr value len =>
      simp only [gcMoveRefList, Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      rfl
    | dataElement roots len payload =>
      simp only [gcMoveRefList] at run
      generalize headRun : gcMoveList conf state roots = result at run
      obtain ⟨rootsMid, middle⟩ := result
      generalize tailRun : gcMoveRefList conf middle tail = result at run
      obtain ⟨tail1, final⟩ := result
      simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, _⟩ := run
      have tailEq : (List.map elLength tail1).sum = (List.map elLength tail).sum :=
        ih (state := middle) (refs1 := tail1) (state1 := final) tailRun
      simp only [heapLength, List.map_cons, List.sum_cons, elLength]
      rw [tailEq]

/-- Original gen_gc_partialScript declaration `gc_forward_ptr_lookup_DataElement`
(also present under the gen_gc path). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_forward_ptr_lookup_DataElement"]
theorem gcForwardPtr_lookup_dataElement' {α β : Type} (hs : List (HeapElement α β))
    (n : Nat) (x : Nat) (a : α) (heap : List (HeapElement α β))
    (n1 : Nat) (xs : List (HeapAddress α)) (l' : Nat) (d : β)
    (premise : gcForwardPtr n hs x a true = (heap, true) ∧
      heapLookup n1 heap = some (.dataElement xs l' d)) :
    heapLookup n1 hs = some (.dataElement xs l' d) := by
  obtain ⟨run, found⟩ := premise
  exact Flapjack.Compiler.Backend.gcForwardPtr_lookup_dataElement hs n x a heap n1 xs l' d
    run found

/-- Original gen_gc_partialScript declaration `gc_forward_ptr_APPEND` (also
present under the data_to_word_gcProof path, with the same statement). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_forward_ptr_APPEND"]
theorem gcForwardPtr_append' {α β : Type} (x0 : List (HeapElement α β)) (n : Nat)
    (a1 : Nat) (a : α) (x1 : List (HeapElement α β))
    (heap1 : List (HeapElement α β))
    (run : gcForwardPtr n (x0 ++ x1) a1 a true = (heap1, true)) :
    if n < heapLength x0 then
      ∃ y0, gcForwardPtr n x0 a1 a true = (y0, true) ∧ heap1 = y0 ++ x1
    else
      ∃ y1, gcForwardPtr (n - heapLength x0) x1 a1 a true = (y1, true) ∧
        heap1 = x0 ++ y1 :=
  Flapjack.Compiler.Backend.gcForwardPtr_append x0 n a1 a x1 heap1 run

/-- HOL `gc_forward_ptr_APPEND_APPEND` (`[local]`): an update confined to
    the middle segment of a three-way split rewrites only that segment and
    preserves its word length. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_forward_ptr_APPEND_APPEND"]
theorem gcForwardPtr_appendAppend {α β : Type} (n : Nat)
    (x0 x1 x2 : List (HeapElement α β)) (a1 : Nat) (a : α)
    (heap1 : List (HeapElement α β))
    (premise : gcForwardPtr n (x0 ++ x1 ++ x2) a1 a true = (heap1, true) ∧
      heapLength x0 ≤ n ∧ n < heapLength (x0 ++ x1)) :
    ∃ y, heap1 = x0 ++ y ++ x2 ∧ heapLength y = heapLength x1 := by
  obtain ⟨run, lower, upper⟩ := premise
  have outer := gcForwardPtr_append' (x0 ++ x1) n a1 a x2 heap1 run
  rw [ite_eq_left upper] at outer
  obtain ⟨y0, runY0, heapEq⟩ := outer
  have inner := gcForwardPtr_append' x0 n a1 a x1 y0 runY0
  have hnot : ¬ n < heapLength x0 := by omega
  rw [ite_eq_right hnot] at inner
  obtain ⟨y1, runY1, eqY1⟩ := inner
  refine ⟨y1, ?_, ?_⟩
  · rw [heapEq, eqY1, List.append_assoc]
  · exact (gcForwardPtr_heapLength (n - heapLength x0) x1 a1 a true y1 true runY1).symm

/-- HOL `heap_segment_gc_forward_ptr` (`[local]`): an update that stays inside
    the `(k, l)` segment leaves the segment's outer parts unchanged.
Length note: HOL is 18 lines; Lean is 30 lines plus 11 lines of untagged
helper proofs (1 declaration, including heapSplit_appendAt) = 41 lines (about
2.3x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_segment_gc_forward_ptr"]
theorem heapSegment_gcForwardPtr {α β : Type} (k l : Nat)
    (heap : List (HeapElement α β)) (x0 x1 x2 : List (HeapElement α β))
    (n a1 : Nat) (a : α) (heap1 : List (HeapElement α β))
    (premise : heapSegment (k, l) heap = some (x0, x1, x2) ∧
      gcForwardPtr n heap a1 a true = (heap1, true) ∧ k ≤ n ∧ n < l) :
    ∃ y, heapSegment (k, l) heap1 = some (x0, y, x2) := by
  obtain ⟨segment, run, lower, upper⟩ := premise
  obtain ⟨heapEq, firstLen, midLen, _⟩ := heapSegment_imp heap k l x0 x1 x2 segment
  rw [← heapEq] at run
  have lower' : heapLength x0 ≤ n := by omega
  have upper' : n < heapLength (x0 ++ x1) := by omega
  obtain ⟨y, heap1Eq, yLen⟩ :=
    gcForwardPtr_appendAppend n x0 x1 x2 a1 a heap1 ⟨run, lower', upper'⟩
  have hlk : ¬ l < heapLength x0 := by omega
  have hsub : l - heapLength x0 = heapLength y := by
    rw [heapLength_append] at midLen
    omega
  have hseg : heapSegment (k, l) (x0 ++ y ++ x2) = some (x0, y, x2) := by
    rw [List.append_assoc]
    simp only [heapSegment]
    rw [← firstLen]
    rw [heapSplit_appendAt x0 (y ++ x2)]
    dsimp only
    rw [ite_eq_right hlk]
    rw [hsub]
    rw [heapSplit_appendAt y x2]
    rfl
  refine ⟨y, ?_⟩
  rw [heap1Eq]
  exact hseg

end Flapjack.Compiler.Backend.GenGcPartial
