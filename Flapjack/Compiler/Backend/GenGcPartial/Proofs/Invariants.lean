module

public import Flapjack.Compiler.Backend.GenGcPartial.Proofs.Simulation

@[expose] public section

/-!
# Auxiliary facts for partial generational collection

Small lemmas about heap sizes, heap splitting and the translation to the major
collector's address space, together with the source-state invariants
(`has_bad_ref`, `balanced_state`, `simple_rel`) used by the quality argument.
-/

namespace Flapjack.Compiler.Backend.GenGcPartial

/-- A data element with a reference payload in the copied heaps, or a data
element with a reference payload in the current generation, is a bad
reference. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "has_bad_ref_def"]
noncomputable def hasBadRef {α β : Type} (conf : Config α) (state : GcState β α) : Prop :=
  (∃ xs len data, .dataElement xs len data ∈ state.h1 ++ state.h2 ∧ conf.isRef data = true) ∨
    ∃ xs len data ptr, conf.genStart ≤ ptr ∧ ptr < conf.refsStart ∧
      heapLookup ptr state.heap = some (.dataElement xs len data) ∧ conf.isRef data = true

open Classical in
/-- The collector's state is balanced: the forwarding pointers in the heap
account for the copied heaps, and the remaining data fits in the source
segments. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "balanced_state_def"]
noncomputable def balancedState {α β : Type} (conf : Config α) (state : GcState β α) : Prop :=
  heapLength (state.heap.filter isForwardPointer) =
      heapLength state.h1 + heapLength state.h2 ∧
    (match heapSegment (conf.genStart, conf.refsStart) state.heap with
    | none => False
    | some (old, _current, refs) =>
      heapLength (state.r1.filter (fun e => decide (isDataElement e))) +
          heapLength (state.r2.filter (fun e => decide (isDataElement e))) +
          heapLength (state.old.filter (fun e => decide (isDataElement e))) ≤
        heapLength (old.filter (fun e => decide (isDataElement e))) +
          heapLength (refs.filter (fun e => decide (isDataElement e))))

open Classical in
/-- Observable quantities preserved by one step of the partial collection. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "simple_rel_def"]
noncomputable def simpleRel {α β : Type} (conf : Config α) (s1 s2 : GcState β α) : Prop :=
  s2.old = s1.old ∧
  heapLength (s2.h1 ++ s2.h2 ++ heapExpand s2.n) =
      heapLength (s1.h1 ++ s1.h2 ++ heapExpand s1.n) ∧
  (s1.a = conf.genStart + heapLength s1.h1 + heapLength s1.h2 →
    s2.a = conf.genStart + heapLength s2.h1 + heapLength s2.h2) ∧
  (List.Forall isDataElement s1.h1 → List.Forall isDataElement s2.h1) ∧
  heapLength (s1.heap.filter (fun e => decide (isDataElement e)) ++ s1.h1 ++ s1.h2) =
      heapLength (s2.heap.filter (fun e => decide (isDataElement e)) ++ s2.h1 ++ s2.h2) ∧
  heapLength (s1.heap.filter isForwardPointer) +
        heapLength (s1.heap.filter (fun e => decide (isDataElement e))) =
      heapLength (s2.heap.filter isForwardPointer) +
        heapLength (s2.heap.filter (fun e => decide (isDataElement e))) ∧
  (balancedState conf s1 → balancedState conf s2) ∧
  (hasBadRef conf s2 → hasBadRef conf s1)

/-- The source relation is reflexive (HOL `simple_rel_refl`, `[local]`). -/
theorem simpleRel_refl {α β : Type} (conf : Config α) (state : GcState β α) :
    simpleRel conf state state := by
  simp [simpleRel]

/-- The source relation is transitive (HOL `simple_rel_trans`, `[local]`). -/
theorem simpleRel_trans {α β : Type} (conf : Config α) (x1 x2 x3 : GcState β α)
    (h12 : simpleRel conf x1 x2) (h23 : simpleRel conf x2 x3) :
    simpleRel conf x1 x3 := by
  simp only [simpleRel] at h12 h23 ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h12
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h23
  exact ⟨g1.trans h1, g2.trans h2, fun h => g3 (h3 h), fun h => g4 (h4 h),
    h5.trans g5, h6.trans g6, fun h => g7 (h7 h), fun h => h8 (g8 h)⟩

/-- A one-element data heap has exactly the protected pointers of its children. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "has_old_ptr_simp"]
theorem hasOldPtr_simp {α β γ : Type} (conf : Config α) (xs : List (HeapAddress β))
    (len : Nat) (payload : γ) :
    hasOldPtr conf [.dataElement xs len payload] = allOldPtrs conf xs := by
  funext ptr
  apply propext
  simp [hasOldPtr, allOldPtrs]

/-- Every heap element occupies at least one word. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "el_length_not_zero"]
theorem elLength_not_zero {α β : Type} (element : HeapElement α β) : elLength element ≠ 0 := by
  cases element
  all_goals simp [elLength]

/-- The encoded length of a cons is the head's length plus the tail's. -/
private theorem heapLength_cons {α β : Type} (element : HeapElement α β)
    (heap : List (HeapElement α β)) :
    heapLength (element :: heap) = elLength element + heapLength heap := by
  simp [heapLength, List.map_cons, List.sum_cons]

/-- Splitting a heap at the length of a prefix returns that prefix and the
rest. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_split_length"]
theorem heapSplit_length {α β : Type} (h1 h2 : List (HeapElement α β)) :
    heapSplit (heapLength h1) (h1 ++ h2) = some (h1, h2) := by
  induction h1 with
  | nil =>
    cases h2 with
    | nil => simp [heapSplit, heapLength]
    | cons head tail => simp [heapSplit, heapLength]
  | cons head tail ih =>
    rw [List.cons_append, heapLength_cons]
    have positive : 0 < elLength head := Nat.pos_of_ne_zero (elLength_not_zero head)
    have fits : ¬ elLength head + heapLength tail < elLength head := by omega
    rw [heapSplit, if_neg (by omega : elLength head + heapLength tail ≠ 0), if_neg fits,
      Nat.add_sub_cancel_left, ih]
    rfl

/-- Restricting the empty heap yields the empty heap. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_restrict_NIL"]
theorem heapRestrict_nil {α β : Type} (start finish : Nat) :
    heapRestrict start finish ([] : List (HeapElement α β)) = [] := by
  by_cases startZero : start = 0
  · by_cases finishZero : finish = 0
    · simp [heapRestrict, heapSegment, heapSplit, heapLength, startZero, finishZero]
    · simp [heapRestrict, heapSegment, heapSplit, heapLength, startZero, finishZero]
  · simp [heapRestrict, heapSegment, heapSplit, startZero]

/-- Translating the empty heap yields the empty heap. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "to_gen_heap_NIL"]
theorem toGenHeap_nil {α β γ : Type} (conf : Config γ) :
    toGenHeap conf ([] : List (HeapElement α β)) = [] := by
  simp [toGenHeap, toGenHeapList, heapRestrict_nil]

/-- Translating the empty heap list yields the empty heap list. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "to_gen_heap_list_NIL"]
theorem toGenHeapList_nil {α β γ : Type} (conf : Config γ) :
    toGenHeapList conf ([] : List (HeapElement α β)) = [] := rfl

/-- Looking up a translated heap list finds a data element exactly when the
source heap does. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml"
  "isSomeDataElement_to_gen_heap_element"]
theorem isSomeDataElement_toGenHeapElement {α β γ : Type} (conf : Config γ)
    (heap : List (HeapElement α β)) (ptr : Nat) :
    isSomeDataElement (heapLookup ptr (heap.map (toGenHeapElement conf))) ↔
      isSomeDataElement (heapLookup ptr heap) := by
  simpa [toGenHeapList] using isSomeDataElement_toGenHeapList conf heap ptr

/-- Translating a heap list preserves its encoded word length. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_length_to_gen_heap_element"]
theorem heapLength_toGenHeapElement {α β γ : Type} (conf : Config γ)
    (heap : List (HeapElement α β)) :
    heapLength (heap.map (toGenHeapElement conf)) = heapLength heap := by
  simpa [toGenHeapList] using heapLength_toGenHeapList conf heap

/-- Translating one heap element preserves its encoded word length. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "el_length_to_gen_heap_element" 1775]
theorem elLength_toGenHeapElement {α β γ : Type} (conf : Config γ)
    (element : HeapElement α β) :
    elLength (toGenHeapElement conf element) = elLength element := by
  cases element
  all_goals simp [toGenHeapElement, elLength]

/-- Moving one root preserves the collector relation (HOL `gc_move_inv`).

The HOL proof is four lines of `every_case_tac` automation; the faithful
case analysis below, with the heap-length arithmetic spelled out, is roughly
forty times longer. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_inv"]
theorem gcMove_inv {α β : Type} (root root' : HeapAddress α) (s1 s2 : GcState α β)
    (conf : Config β)
    (run : gcMove conf s1 root = (root', s2) ∧ s2.ok = true) :
    simpleRel conf s1 s2 := by
  obtain ⟨run, ok⟩ := run
  cases root with
  | data d =>
      simp only [gcMove, Prod.mk.injEq] at run
      obtain ⟨-, rfl⟩ := run
      exact simpleRel_refl conf s1
  | pointer ptr d =>
      by_cases outside : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
      · simp only [gcMove, outside, ↓reduceIte, Prod.mk.injEq] at run
        obtain ⟨-, rfl⟩ := run
        unfold simpleRel
        refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
        · intro ha
          exact ha
        · intro h
          exact h
        · intro h
          exact h
        · intro h
          exact h
      · cases lookup : heapLookup ptr s1.heap with
        | none =>
            simp only [gcMove, outside, ↓reduceIte, lookup, Prod.mk.injEq] at run
            obtain ⟨-, rfl⟩ := run
            simp at ok
        | some element =>
            cases element with
            | unused len =>
                simp only [gcMove, outside, ↓reduceIte, lookup, Prod.mk.injEq] at run
                obtain ⟨-, rfl⟩ := run
                simp at ok
            | forwardPointer p v len =>
                simp only [gcMove, outside, ↓reduceIte, lookup, Prod.mk.injEq] at run
                obtain ⟨-, rfl⟩ := run
                exact simpleRel_refl conf s1
            | dataElement ys len payload =>
                simp only [gcMove, outside, ↓reduceIte, lookup, Prod.mk.injEq] at run
                obtain ⟨-, hs⟩ := run
                obtain ⟨before, after, heapEq, ptrEq⟩ :=
                  heapLookup_split s1.heap ptr (.dataElement ys len payload) lookup
                have hbounds : conf.genStart ≤ ptr ∧ ptr < conf.refsStart := by
                  omega
                have hlenElem :
                    heapLength [HeapElement.dataElement ys len payload] = len + 1 := by
                  simp [heapLength, elLength]
                have hdataElem :
                    isDataElement (α := α) (β := β) (.dataElement ys len payload) :=
                  ⟨ys, len, payload, rfl⟩
                have hnotFwd :
                    ¬ isDataElement (α := α) (β := β)
                      (.forwardPointer s1.a d len : HeapElement α β) := by
                  intro h
                  obtain ⟨xs', len', data', heq⟩ := h
                  cases heq
                have hfwdElem :
                    isForwardPointer (.dataElement ys len payload : HeapElement α β) = false :=
                  rfl
                have hfwdNew :
                    isForwardPointer (.forwardPointer s1.a d len : HeapElement α β) = true :=
                  rfl
                set okIn : Bool :=
                    (((s1.ok && decide (ptr < heapLength s1.heap)) &&
                      decide (len + 1 ≤ s1.n)) && !(conf.isRef payload)) with hokIn
                cases fwd : gcForwardPtr ptr s1.heap s1.a d okIn with
                | mk heap' okv =>
                    have hs_ok_eq :
                        s2.ok = (gcForwardPtr ptr s1.heap s1.a d okIn).2 := by
                      rw [← hs]
                    rw [hs_ok_eq, fwd] at ok
                    have okvTrue : okv = true := ok
                    have runPair : gcForwardPtr ptr s1.heap s1.a d okIn = (heap', true) := by
                      rw [fwd, okvTrue]
                    have okInTrue : okIn = true :=
                      gcForwardPtr_ok s1.heap ptr s1.a d okIn heap' runPair
                    have hbound : len + 1 ≤ s1.n := by
                      rw [hokIn] at okInTrue
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at okInTrue
                      omega
                    have heapRun :
                        gcForwardPtr ptr s1.heap s1.a d okIn =
                          (before ++ .forwardPointer s1.a d len :: after, okIn) := by
                      rw [heapEq, ptrEq]
                      rw [gcForwardPtr_thm before after ys len payload s1.a d okIn]
                    have heapEq2 : heap' = before ++ .forwardPointer s1.a d len :: after := by
                      have h2' : (heap', okv) =
                          (before ++ .forwardPointer s1.a d len :: after, okIn) := by
                        rw [← fwd]
                        exact heapRun
                      simp only [Prod.mk.injEq] at h2'
                      exact h2'.1
                    have hs_h2 :
                        s2.h2 = s1.h2 ++ [HeapElement.dataElement ys len payload] := by
                      rw [← hs]
                    have hs_n : s2.n = s1.n - (len + 1) := by
                      rw [← hs]
                    have hs_a : s2.a = s1.a + len + 1 := by
                      rw [← hs]
                    have hs_heap :
                        s2.heap = before ++ .forwardPointer s1.a d len :: after := by
                      rw [← hs]
                      show (gcForwardPtr ptr s1.heap s1.a d okIn).1 =
                        before ++ .forwardPointer s1.a d len :: after
                      rw [fwd, heapEq2]
                    have hs_old : s2.old = s1.old := by rw [← hs]
                    have hs_h1 : s2.h1 = s1.h1 := by rw [← hs]
                    have hs_r1 : s2.r1 = s1.r1 := by rw [← hs]
                    have hs_r2 : s2.r2 = s1.r2 := by rw [← hs]
                    have runTrue :
                        gcForwardPtr ptr s1.heap s1.a d true =
                          (before ++ .forwardPointer s1.a d len :: after, true) := by
                      rw [okInTrue] at heapRun
                      exact heapRun
                    have runTrue2 :
                        gcForwardPtr ptr s1.heap s1.a d true = (s2.heap, true) := by
                      rw [hs_heap]
                      exact runTrue
                    unfold simpleRel
                    refine ⟨hs_old, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [hs_h1, hs_h2, hs_n]
                      simp only [heapLength_append, heapLength_heapExpand, hlenElem]
                      omega
                    · intro ha
                      rw [hs_a, hs_h1, hs_h2]
                      simp only [heapLength_append, hlenElem]
                      omega
                    · intro h
                      rw [hs_h1]
                      exact h
                    · rw [heapEq, hs_heap, hs_h1, hs_h2]
                      simp [List.filter_append, hdataElem, hnotFwd, heapLength, elLength]
                      omega
                    · rw [heapEq, hs_heap]
                      simp [List.filter_append, hfwdElem, hfwdNew, hdataElem, hnotFwd,
                        heapLength, elLength]
                      omega
                    · intro bal
                      obtain ⟨balLen, balSeg⟩ := bal
                      constructor
                      · rw [hs_heap, hs_h1, hs_h2]
                        rw [heapEq] at balLen
                        simp [List.filter_append, hfwdElem, hfwdNew, heapLength, elLength]
                          at balLen ⊢
                        omega
                      · rw [hs_heap, hs_old, hs_r1, hs_r2]
                        cases seg : heapSegment (conf.genStart, conf.refsStart) s1.heap with
                        | none =>
                            simp only [seg] at balSeg
                        | some triple =>
                            obtain ⟨x0, x1, x2⟩ := triple
                            obtain ⟨y, hseg⟩ :=
                              heapSegment_gcForwardPtr s1.heap
                                (before ++ .forwardPointer s1.a d len :: after)
                                conf.genStart conf.refsStart ptr s1.a d x0 x1 x2 seg runTrue
                                hbounds.1 hbounds.2
                            rw [hseg]
                            simp only [seg] at balSeg
                            exact balSeg
                    · intro bad
                      obtain hfirst | hsecond := bad
                      · obtain ⟨xs', len', data', mem, isref⟩ := hfirst
                        rw [hs_h1, hs_h2] at mem
                        simp only [List.mem_append, List.mem_singleton] at mem
                        obtain hin | hin2 | heqElem := mem
                        · exact Or.inl ⟨xs', len', data', List.mem_append_left _ hin, isref⟩
                        · exact Or.inl ⟨xs', len', data', List.mem_append_right _ hin2, isref⟩
                        · injection heqElem with hxs hlen hdata
                          rw [hdata] at isref
                          refine Or.inr ⟨ys, len, payload, ptr, hbounds.1, hbounds.2, lookup,
                            isref⟩
                      · obtain ⟨xs', len', data', p, ge, lt, lu, isref⟩ := hsecond
                        exact Or.inr ⟨xs', len', data', p, ge, lt,
                          gcForwardPtr_lookup_dataElement s1.heap ptr s1.a d s2.heap p xs' len'
                            data' runTrue2 lu, isref⟩

end Flapjack.Compiler.Backend.GenGcPartial
