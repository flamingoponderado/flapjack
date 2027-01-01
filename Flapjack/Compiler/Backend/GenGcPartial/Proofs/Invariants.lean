module

public import Flapjack.Compiler.Backend.GenGcPartial.Proofs.Simulation
public import Flapjack.Compiler.Backend.GenGcPartial.Proofs.Progress
public import Flapjack.Compiler.Backend.GcShared.HeapLookupFacts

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
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "simple_rel_refl"]
theorem simpleRel_refl {α β : Type} (conf : Config α) (state : GcState β α) :
    simpleRel conf state state := by
  simp [simpleRel]

/-- The source relation is transitive (HOL `simple_rel_trans`, `[local]`). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "simple_rel_trans"]
theorem simpleRel_trans {α β : Type} (conf : Config α) (x1 x2 x3 : GcState β α)
    (h : simpleRel conf x1 x2 ∧ simpleRel conf x2 x3) :
    simpleRel conf x1 x3 := by
  obtain ⟨h12, h23⟩ := h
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
    rw [heapSplit, ite_eq_right (by omega : elLength head + heapLength tail ≠ 0), ite_eq_right fits,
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

/-- HOL `heap_lookup_to_gen_heap_element` ([local]): the same translated lookup
equivalence under the source declaration's own name. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml"
  "heap_lookup_to_gen_heap_element"]
theorem heapLookup_toGenHeapElement {α β γ : Type}
    (heapCurrent : List (HeapElement α β)) (i : Nat) (conf : Config γ) :
    isSomeDataElement (heapLookup i (heapCurrent.map (toGenHeapElement conf))) ↔
      isSomeDataElement (heapLookup i heapCurrent) :=
  isSomeDataElement_toGenHeapElement conf heapCurrent i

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

/-- HOL `el_length_to_gen_heap_element` ([local], source line 902): the same
statement in the explicit-binder order `h` then free `conf`. Length note: HOL
is 5 lines (902-906); Lean is 4 lines plus the 5-line 1775 proof (about 1.8x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "el_length_to_gen_heap_element" 902]
theorem elLength_toGenHeapElement_local {α β γ : Type} (element : HeapElement α β)
    (conf : Config γ) :
    elLength (toGenHeapElement conf element) = elLength element :=
  elLength_toGenHeapElement conf element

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
                              heapSegment_gcForwardPtr conf.genStart conf.refsStart s1.heap
                                x0 x1 x2 ptr s1.a d
                                (before ++ .forwardPointer s1.a d len :: after)
                                ⟨seg, runTrue, hbounds.1, hbounds.2⟩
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

/-- Moving a list of roots preserves the collector relation (HOL
`gc_move_list_inv`). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_inv"]
theorem gcMoveList_inv {α β : Type} (roots roots' : List (HeapAddress α))
    (s1 s2 : GcState α β) (conf : Config β)
    (run : gcMoveList conf s1 roots = (roots', s2) ∧ s2.ok = true) :
    simpleRel conf s1 s2 := by
  obtain ⟨run, ok⟩ := run
  induction roots generalizing s1 roots' s2 with
  | nil =>
      simp only [gcMoveList, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact simpleRel_refl conf s1
  | cons root roots ih =>
      simp only [gcMoveList] at run
      generalize headRun : gcMove conf s1 root = result at run
      obtain ⟨rootMid, middle⟩ := result
      generalize tailRun : gcMoveList conf middle roots = result at run
      obtain ⟨tail, final⟩ := result
      simp only [Prod.mk.injEq] at run
      obtain ⟨-, rfl⟩ := run
      have middleOk : middle.ok = true :=
        gcMoveList_ok' conf roots tail middle final ⟨tailRun, ok⟩
      have head : simpleRel conf s1 middle :=
        gcMove_inv root rootMid s1 middle conf ⟨headRun, middleOk⟩
      have rest : simpleRel conf middle final :=
        ih (s1 := middle) (roots' := tail) (s2 := final) tailRun ok
      exact simpleRel_trans conf s1 middle final ⟨head, rest⟩

/-- Moving a list of reference elements preserves the collector relation (HOL
`gc_move_ref_list_inv`). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_ref_list_inv"]
theorem gcMoveRefList_inv {α β γ : Type} (refs refs' : List (HeapElement α β))
    (s1 s2 : GcState α γ) (conf : Config γ)
    (run : gcMoveRefList conf s1 refs = (refs', s2) ∧ s2.ok = true) :
    simpleRel conf s1 s2 := by
  obtain ⟨run, ok⟩ := run
  induction refs generalizing s1 refs' s2 with
  | nil =>
      simp only [gcMoveRefList, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact simpleRel_refl conf s1
  | cons head tail ih =>
      cases head with
      | unused len =>
          simp only [gcMoveRefList, Prod.mk.injEq] at run
          obtain ⟨-, rfl⟩ := run
          simp at ok
      | forwardPointer ptr value len =>
          simp only [gcMoveRefList, Prod.mk.injEq] at run
          obtain ⟨-, rfl⟩ := run
          simp at ok
      | dataElement pointers len payload =>
          simp only [gcMoveRefList] at run
          generalize headRun : gcMoveList conf s1 pointers = result at run
          obtain ⟨pointersMid, middle⟩ := result
          generalize tailRun : gcMoveRefList conf middle tail = result at run
          obtain ⟨tail1, final⟩ := result
          simp only [Prod.mk.injEq] at run
          obtain ⟨-, rfl⟩ := run
          have middleOk : middle.ok = true :=
            gcMoveRefList_ok' conf tail tail1 middle final ⟨tailRun, ok⟩
          have head : simpleRel conf s1 middle :=
            gcMoveList_inv pointers pointersMid s1 middle conf ⟨headRun, middleOk⟩
          have rest : simpleRel conf middle final :=
            ih (s1 := middle) (refs' := tail1) (s2 := final) tailRun ok
          exact simpleRel_trans conf s1 middle final ⟨head, rest⟩

/-- Scanning copied data preserves the collector relation (HOL
`gc_move_data_inv`).  The HOL proof is about twenty lines of `every_case_tac`
and `fs` automation; the explicit recursion-induction case analysis below is
roughly eight times longer. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_inv"]
theorem gcMoveData_inv {α β : Type} (conf : Config β) (s1 s2 : GcState α β)
    (run : gcMoveData conf s1 = s2 ∧ s2.ok = true) :
    simpleRel conf s1 s2 := by
  obtain ⟨run, ok⟩ := run
  revert s2
  classical
  induction s1 using gcMoveData.induct conf with
  | case1 state empty =>
    intro s2 run ok
    unfold gcMoveData at run
    simp only [empty] at run
    subst s2
    exact simpleRel_refl conf state
  | case2 state head tail heap over =>
    intro s2 run ok
    unfold gcMoveData at run
    simp only [heap, over, ↓reduceIte] at run
    rw [← run] at ok
    simp at ok
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
    intro s2 run ok
    unfold gcMoveData at run
    simp only [heap, bounded, ↓reduceIte, move] at run
    set next : GcState α β :=
      { old := middle.old, h1 := middle.h1 ++ [HeapElement.dataElement roots1 len payload],
        h2 := List.drop 1 middle.h2, r4 := middle.r4, r3 := middle.r3, r2 := middle.r2,
        r1 := middle.r1, a := middle.a, n := middle.n, ok := flag, heap := middle.heap,
        heap0 := middle.heap0 } with hnext
    have nextOk : flag = true := by
      have := gcMoveData_ok' conf next s2 ⟨run, ok⟩
      simpa [hnext] using this
    simp only [flag, Bool.and_eq_true, decide_eq_true_eq] at nextOk
    obtain ⟨⟨middleOk, -⟩, middleHead⟩ := nextOk
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp middleHead
    have nextH1 : next.h1 = middle.h1 ++ [HeapElement.dataElement roots1 len payload] := by
      rw [hnext]
    have nextH2 : next.h2 = rest := by
      rw [hnext, hrest]
      rfl
    have nextHeap : next.heap = middle.heap := by rw [hnext]
    have nextOld : next.old = middle.old := by rw [hnext]
    have nextA : next.a = middle.a := by rw [hnext]
    have nextN : next.n = middle.n := by rw [hnext]
    have nextR1 : next.r1 = middle.r1 := by rw [hnext]
    have nextR2 : next.r2 = middle.r2 := by rw [hnext]
    have hElemLen : heapLength [HeapElement.dataElement roots1 len payload] = len + 1 := by
      simp [heapLength, elLength]
    have hHeadLenCons :
        heapLength (HeapElement.dataElement roots len payload :: rest) =
          len + 1 + heapLength rest := by
      simp [heapLength, elLength, List.map_cons, List.sum_cons]
    have hElemH1 :
        heapLength (middle.h1 ++ [HeapElement.dataElement roots1 len payload]) =
          heapLength middle.h1 + (len + 1) := by
      rw [heapLength_append, hElemLen]
    have hHeadH2 : heapLength middle.h2 = len + 1 + heapLength rest := by
      rw [hrest, hHeadLenCons]
    have hElemData :
        isDataElement (α := α) (β := β) (HeapElement.dataElement roots1 len payload) :=
      ⟨roots1, len, payload, rfl⟩
    have hHeadData :
        isDataElement (α := α) (β := β) (HeapElement.dataElement roots len payload) :=
      ⟨roots, len, payload, rfl⟩
    have hElemFwd :
        isForwardPointer (HeapElement.dataElement roots1 len payload : HeapElement α β) = false :=
      rfl
    have hHeadFwd :
        isForwardPointer (HeapElement.dataElement roots len payload : HeapElement α β) = false :=
      rfl
    have rel1 : simpleRel conf state middle :=
      gcMoveList_inv roots roots1 state middle conf ⟨move, middleOk⟩
    have rel3 : simpleRel conf next s2 := ih s2 run ok
    have rel2 : simpleRel conf middle next := by
      unfold simpleRel
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [nextOld]
      · rw [nextH1, nextH2, nextN, hrest]
        simp only [List.append_assoc, heapLength_append, hElemLen, hHeadLenCons]
        omega
      · intro ha
        rw [nextA, nextH1, nextH2, hElemH1]
        omega
      · intro hf
        rw [nextH1]
        rw [List.forall_iff_forall_mem]
        intro e he
        rw [List.mem_append] at he
        obtain hin | hinE := he
        · exact List.forall_iff_forall_mem.mp hf e hin
        · rw [List.mem_singleton] at hinE
          rw [hinE]
          exact hElemData
      · rw [nextHeap, nextH1, nextH2, hrest]
        simp only [List.append_assoc, heapLength_append, hElemLen, hHeadLenCons]
      · rw [nextHeap]
      · intro bal
        obtain ⟨balLen, balSeg⟩ := bal
        constructor
        · rw [nextHeap, nextH1, nextH2]
          simp only [heapLength_append, hElemLen]
          omega
        · rw [nextHeap, nextR1, nextR2, nextOld]
          exact balSeg
      · intro bad
        unfold hasBadRef at bad ⊢
        obtain hfirst | hsecond := bad
        · obtain ⟨xs, size, data, mem, isref⟩ := hfirst
          rw [nextH1, nextH2] at mem
          simp only [List.append_assoc, List.mem_append, List.mem_singleton] at mem
          obtain hin | hinE | hinRest := mem
          · exact Or.inl ⟨xs, size, data, List.mem_append_left _ hin, isref⟩
          · have hdata : data = payload := by
              injection hinE with _ _ hd
            rw [hdata] at isref
            refine Or.inl ⟨roots, len, payload, List.mem_append_right _ ?_, isref⟩
            rw [hrest]
            exact List.mem_cons_self
          · refine Or.inl ⟨xs, size, data, List.mem_append_right _ ?_, isref⟩
            rw [hrest]
            exact List.mem_cons_of_mem _ hinRest
        · obtain ⟨xs, size, data, ptr, ge, lt, lu, isref⟩ := hsecond
          rw [nextHeap] at lu
          exact Or.inr ⟨xs, size, data, ptr, ge, lt, lu, isref⟩
    have rel12 : simpleRel conf state next :=
      simpleRel_trans conf state middle next ⟨rel1, rel2⟩
    exact simpleRel_trans conf state next s2 ⟨rel12, rel3⟩
  | case4 state head tail heap bounded notData =>
    intro s2 run ok
    cases head with
    | unused len =>
      unfold gcMoveData at run
      simp only [heap, bounded, ↓reduceIte] at run
      rw [← run] at ok
      simp at ok
    | forwardPointer ptr value len =>
      unfold gcMoveData at run
      simp only [heap, bounded, ↓reduceIte] at run
      rw [← run] at ok
      simp at ok
    | dataElement roots len payload => exact False.elim (notData roots len payload rfl)

/-- HOL `roots_ok_APPEND`, a local helper: a root list whose concatenation is
valid is valid on both halves. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "roots_ok_APPEND"]
theorem rootsOk_append {α β γ : Type} (left right : List (HeapAddress α))
    (heap : List (HeapElement β γ)) :
    rootsOk (left ++ right) heap → rootsOk left heap ∧ rootsOk right heap := by
  intro h
  constructor
  · intro ptr value member
    exact h ptr value (List.mem_append_left _ member)
  · intro ptr value member
    exact h ptr value (List.mem_append_right _ member)

/-- HOL `roots_ok_CONS`, a local helper: the tail of a valid root list is
valid. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "roots_ok_CONS"]
theorem rootsOk_cons {α β γ : Type} (head : HeapAddress α) (tail : List (HeapAddress α))
    (heap : List (HeapElement β γ)) :
    rootsOk (head :: tail) heap → rootsOk tail heap := by
  intro h ptr value member
  exact h ptr value (List.mem_cons_of_mem _ member)

/-- HOL `heap_segment_length`, a local helper: splitting at the two heap-length
boundaries returns the three original heaps. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_segment_length"]
theorem heapSegment_length {α β : Type} (h1 h2 h3 : List (HeapElement α β)) :
    heapSegment (heapLength h1, heapLength h1 + heapLength h2) (h1 ++ h2 ++ h3) =
      some (h1, h2, h3) := by
  simp only [heapSegment]
  rw [List.append_assoc, heapSplit_length]
  simp [heapSplit_length]

/-- HOL `APPEND_LENGTH_IMP`, a local helper: concatenations of equal length
have equal halves. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "APPEND_LENGTH_IMP"]
theorem appendLengthImp {α : Type} (a c b d : List α)
    (h : a ++ b = c ++ d ∧ a.length = c.length) : a = c ∧ b = d := by
  obtain ⟨heq, hlen⟩ := h
  have htake : a = c := by
    have h1 : List.take a.length (a ++ b) = a := List.take_left
    rw [heq, List.take_append_of_le_length (by omega)] at h1
    rw [hlen, List.take_length] at h1
    exact h1.symm
  subst htake
  exact ⟨rfl, List.append_cancel_left heq⟩

/-- HOL `ADDR_MAP_ID`, a local helper: an address renaming that fixes every
pointer in the list leaves the list unchanged. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "ADDR_MAP_ID"]
theorem addrMap_id {α : Type} (xs : List (HeapAddress α)) (f : Nat → Nat)
    (h : ∀ x u, .pointer x u ∈ xs → x = f x) : xs = addrMap f xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      have htail : ∀ x u, .pointer x u ∈ tail → x = f x :=
        fun x u hx => h x u (List.mem_cons_of_mem _ hx)
      cases head with
      | data value =>
          show .data value :: tail = addrMap f (.data value :: tail)
          rw [addrMap]
          exact congrArg (List.cons (.data value)) (ih htail)
      | pointer address value =>
          have haddr : address = f address := h address value (List.mem_cons_self ..)
          have hstep : addrMap f (.pointer address value :: tail) =
              .pointer (f address) value :: addrMap f tail := rfl
          show .pointer address value :: tail = addrMap f (.pointer address value :: tail)
          rw [hstep, ← haddr]
          exact congrArg (List.cons (.pointer address value)) (ih htail)

/-- HOL `heap_lookup_GT_FALSE`, a local helper: a lookup past the heap length
cannot return a data element. Length note: HOL is 12 lines (1803-1814); Lean is
26 lines (about 2.2x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_lookup_GT_FALSE"]
theorem heapLookup_gt_false {α β : Type} (xs : List (HeapElement α β)) (n : Nat)
    (h : ¬ n < heapLength xs) : ¬ isSomeDataElement (heapLookup n xs) := by
  induction xs generalizing n with
  | nil =>
      intro hsome
      obtain ⟨xs', len', data', heq⟩ := hsome
      simp [heapLookup] at heq
  | cons head tail ih =>
      intro hsome
      have hlen : heapLength (head :: tail) = elLength head + heapLength tail := by
        simp [heapLength]
      by_cases hzero : n = 0
      · subst hzero
        rw [heapLookup] at hsome
        obtain ⟨xs', len', data', heq⟩ := hsome
        have hpos : 0 < elLength head := Nat.pos_of_ne_zero (elLength_not_zero head)
        omega
      · by_cases hlt : n < elLength head
        · rw [heapLookup] at hsome
          simp only [ite_eq_right hzero, ite_eq_left hlt] at hsome
          obtain ⟨xs', len', data', heq⟩ := hsome
          simp at heq
        · rw [heapLookup] at hsome
          simp only [ite_eq_right hzero, ite_eq_right hlt] at hsome
          refine ih (n - elLength head) ?_ hsome
          omega

/-- HOL `refs_to_roots_APPEND` ([local]): extracting reference roots distributes
over concatenation. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "refs_to_roots_APPEND"]
theorem refsToRoots_append {α β γ : Type} (xs ys : List (HeapElement α γ))
    (conf : Config β) :
    refsToRoots conf (xs ++ ys) = refsToRoots conf xs ++ refsToRoots conf ys := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | unused len => simp [refsToRoots, ih]
      | forwardPointer ptr value len => simp [refsToRoots, ih]
      | dataElement ptrs len payload =>
          simp only [refsToRoots, List.cons_append, List.append_assoc, ih]

/-- HOL `has_old_ptr_APPEND` ([local]): old-generation pointers of a
concatenation are the union of those of the two heaps. Length note: HOL is
7 lines (391-397); Lean is 18 lines (about 2.6x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "has_old_ptr_APPEND"]
theorem hasOldPtr_append {α β γ : Type} (xs ys : List (HeapElement β γ))
    (conf : Config α) :
    hasOldPtr conf (xs ++ ys) =
      fun ptr => hasOldPtr conf xs ptr ∨ hasOldPtr conf ys ptr := by
  funext ptr
  apply propext
  constructor
  · intro h
    obtain ⟨ptrs, len, payload, value, member, ptrMem, outside⟩ := h
    rw [List.mem_append] at member
    obtain hin | hin := member
    · exact Or.inl ⟨ptrs, len, payload, value, hin, ptrMem, outside⟩
    · exact Or.inr ⟨ptrs, len, payload, value, hin, ptrMem, outside⟩
  · intro h
    obtain ⟨ptrs, len, payload, value, member, ptrMem, outside⟩ |
        ⟨ptrs, len, payload, value, member, ptrMem, outside⟩ := h
    · exact ⟨ptrs, len, payload, value, List.mem_append_left _ member, ptrMem, outside⟩
    · exact ⟨ptrs, len, payload, value, List.mem_append_right _ member, ptrMem, outside⟩

/-- HOL `to_gen_heap_address_11`: the address translation is injective. The HOL
proof is a one-line `Cases \\ Cases_on y \\ fs [to_gen_heap_address_def] \\ rw
[] \\ fs []`; this explicit case split of the two constructors and the three
translation branches is the faithful rendering of the same case analysis.
Length note: HOL is 7 lines (908-914); Lean is 72 lines (about 10.3x,
disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "to_gen_heap_address_11"]
theorem toGenHeapAddress_11 {α β : Type} (x y : HeapAddress α) (conf : Config β)
    (h : toGenHeapAddress conf x = toGenHeapAddress conf y) : x = y := by
  cases x with
  | data a =>
      cases y with
      | data b =>
          simp only [toGenHeapAddress] at h
          injection h with h1
          injection h1 with h2
          rw [h2]
      | pointer ptr b =>
          simp only [toGenHeapAddress] at h
          by_cases hp : ptr < conf.genStart
          · rw [ite_eq_left hp] at h
            cases h
          · by_cases hr : conf.refsStart ≤ ptr
            · rw [ite_eq_right hp, ite_eq_left hr] at h
              cases h
            · rw [ite_eq_right hp, ite_eq_right hr] at h
              cases h
  | pointer ptr a =>
      cases y with
      | data b =>
          simp only [toGenHeapAddress] at h
          by_cases hp : ptr < conf.genStart
          · rw [ite_eq_left hp] at h
            cases h
          · by_cases hr : conf.refsStart ≤ ptr
            · rw [ite_eq_right hp, ite_eq_left hr] at h
              cases h
            · rw [ite_eq_right hp, ite_eq_right hr] at h
              cases h
      | pointer ptr' b =>
          simp only [toGenHeapAddress] at h
          by_cases hp : ptr < conf.genStart
          · rw [ite_eq_left hp] at h
            by_cases hp' : ptr' < conf.genStart
            · rw [ite_eq_left hp'] at h
              injection h with h1
              injection h1
            · by_cases hr' : conf.refsStart ≤ ptr'
              · rw [ite_eq_right hp', ite_eq_left hr'] at h
                injection h with h1
                injection h1
              · rw [ite_eq_right hp', ite_eq_right hr'] at h
                cases h
          · by_cases hr : conf.refsStart ≤ ptr
            · rw [ite_eq_right hp, ite_eq_left hr] at h
              by_cases hp' : ptr' < conf.genStart
              · rw [ite_eq_left hp'] at h
                injection h with h1
                injection h1
              · by_cases hr' : conf.refsStart ≤ ptr'
                · rw [ite_eq_right hp', ite_eq_left hr'] at h
                  injection h with h1
                  injection h1
                · rw [ite_eq_right hp', ite_eq_right hr'] at h
                  cases h
            · rw [ite_eq_right hp, ite_eq_right hr] at h
              by_cases hp' : ptr' < conf.genStart
              · rw [ite_eq_left hp'] at h
                cases h
              · by_cases hr' : conf.refsStart ≤ ptr'
                · rw [ite_eq_right hp', ite_eq_left hr'] at h
                  cases h
                · rw [ite_eq_right hp', ite_eq_right hr'] at h
                  injection h with hptr hreal
                  have hg : conf.genStart ≤ ptr := by omega
                  have hg' : conf.genStart ≤ ptr' := by omega
                  have hptr_eq : ptr = ptr' := by omega
                  injection hreal with hval
                  rw [hptr_eq, hval]

/-- HOL `MAP_to_gen_heap_address_11` ([local]): mapping the injective address
translation is injective on address lists. Length note: HOL is 8 lines
(916-923); Lean is 18 lines (about 2.2x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "MAP_to_gen_heap_address_11"]
theorem map_toGenHeapAddress_11 {α β : Type} (x y : List (HeapAddress α))
    (conf : Config β) :
    (x.map (toGenHeapAddress conf) = y.map (toGenHeapAddress conf)) ↔ x = y := by
  constructor
  · intro h
    induction x generalizing y with
    | nil =>
      cases y with
      | nil => rfl
      | cons head tail => simp at h
    | cons head tail ih =>
      cases y with
      | nil => simp at h
      | cons head' tail' =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [toGenHeapAddress_11 head head' conf h.1, ih tail' h.2]
  · intro h
    rw [h]

/-- HOL `gc_move_list_APPEND` ([local]) for the major collector's
`gen_gc$gc_move_list`: moving a concatenated root list splits into the two
successive moves, with the results concatenated. Length note: HOL is 12 lines
(759-770); Lean is 26 lines (about 2.2x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_APPEND"]
theorem gcMoveList_append {α β : Type} (conf : GenGc.Config β) (state0 : GcState α β)
    (xs ys : List (HeapAddress α)) (roots' : List (HeapAddress α)) (state' : GcState α β)
    (h : GenGc.gcMoveList conf state0 (xs ++ ys) = (roots', state')) :
    ∃ roots1 roots2, ∃ state1 : GcState α β,
      GenGc.gcMoveList conf state0 xs = (roots1, state1) ∧
      GenGc.gcMoveList conf state1 ys = (roots2, state') ∧
      roots' = roots1 ++ roots2 := by
  induction xs generalizing state0 roots' state' with
  | nil => exact ⟨[], roots', state0, rfl, h, by simp⟩
  | cons root roots ih =>
      rw [List.cons_append] at h
      simp only [GenGc.gcMoveList] at h
      rcases h1 : GenGc.gcMove conf state0 root with ⟨root1, state1⟩
      rw [h1] at h
      dsimp only at h
      rcases h2 : GenGc.gcMoveList conf state1 (roots ++ ys) with ⟨roots2, state2⟩
      rw [h2] at h
      dsimp only at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hr, hs⟩
      rw [← hr, ← hs]
      obtain ⟨roots1, roots2', state1', h3, h4, h5⟩ := ih state1 roots2 state2 h2
      refine ⟨root1 :: roots1, roots2', state1', ?_, h4, ?_⟩
      · simp [GenGc.gcMoveList, h1, h3]
      · rw [h5]
        rfl

/-- HOL `gc_forward_ptr_data_pres` ([local]): forwarding preserves data-element membership, up
to the element found at the forwarded offset. Length note: HOL is 15 lines
(925-939); Lean is 37 lines (about 2.5x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_forward_ptr_data_pres"]
theorem gcForwardPtr_data_pres {α β : Type} (x : List (HeapElement α β))
    (a ptr : Nat) (d : α) (ok : Bool) (x' : List (HeapElement α β)) (ok' : Bool)
    (xs : List (HeapAddress α)) (l : Nat) (dd : β)
    (h : gcForwardPtr a x ptr d ok = (x', ok')) :
    (HeapElement.dataElement xs l dd ∈ x ↔
      HeapElement.dataElement xs l dd ∈ x' ∨ heapLookup a x = some (.dataElement xs l dd)) := by
  induction x generalizing a ptr d ok x' ok' with
  | nil =>
      simp only [gcForwardPtr] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [heapLookup]
  | cons head tail ih =>
      by_cases hzero : a = 0
      · simp only [gcForwardPtr, ite_eq_left hzero] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [heapLookup]
        simp only [hzero, ite_true, List.mem_cons, Option.some.injEq, reduceCtorEq, false_or,
          eq_comm]
        exact or_comm
      · by_cases hlt : a < elLength head
        · simp only [gcForwardPtr, ite_eq_right hzero, ite_eq_left hlt] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [heapLookup]
          simp [hzero, hlt]
        · simp only [gcForwardPtr, ite_eq_right hzero, ite_eq_right hlt] at h
          cases hrec : gcForwardPtr (a - elLength head) tail ptr d ok with
          | mk ys ok1 =>
            rw [hrec] at h
            dsimp only at h
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨hx, hok⟩
            rw [← hx]
            rw [heapLookup]
            simp only [hzero, ite_false, hlt, List.mem_cons]
            have ih' := ih (a - elLength head) ptr d ok ys ok1 hrec
            simp only [ih']
            tauto

/-- HOL `FILTER_isForward_to_gen` ([local]): if the translated heap list has no forwarding
pointers then neither does the source list. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "FILTER_isForward_to_gen"]
theorem filter_isForward_toGen {α β γ : Type} (xs : List (HeapElement α β)) (conf : Config γ)
    (h : (toGenHeapList conf xs).filter isForwardPointer = []) :
    xs.filter isForwardPointer = [] := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | unused n =>
          have h' : (toGenHeapList conf tail).filter isForwardPointer = [] := by
            simpa [toGenHeapList, toGenHeapElement, isForwardPointer] using h
          simpa [toGenHeapList, toGenHeapElement, isForwardPointer] using ih h'
      | forwardPointer ptr a len =>
          simp [toGenHeapList, toGenHeapElement, isForwardPointer] at h
      | dataElement ptrs len payload =>
          have h' : (toGenHeapList conf tail).filter isForwardPointer = [] := by
            simpa [toGenHeapList, toGenHeapElement, isForwardPointer] using h
          simpa [toGenHeapList, toGenHeapElement, isForwardPointer] using ih h'

/-- HOL `isSomeData_to_gen_heap_IMP` ([local]): a data element found in the translated heap
list is also found in the source heap. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "isSomeData_to_gen_heap_IMP"]
theorem isSomeData_toGenHeap_imp {α β γ : Type} (xs : List (HeapElement α β)) (ptr : Nat)
    (conf : Config γ) (ys : List (HeapAddress (DataSort (HeapAddress α) α))) (l : Nat) (d : β)
    (h : heapLookup ptr (toGenHeapList conf xs) = some (.dataElement ys l d)) :
    isSomeDataElement (heapLookup ptr xs) := by
  have h' : isSomeDataElement (heapLookup ptr (toGenHeapList conf xs)) := ⟨ys, l, d, h⟩
  simpa [toGenHeapList] using (isSomeDataElement_toGenHeapElement conf xs ptr).mp h'

/-- HOL `to_gen_heap_element_isSomeData` ([local]): the translated heap list finds a data
element only where the source heap does. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "to_gen_heap_element_isSomeData"]
theorem toGenHeapElement_isSomeData {α β : Type} (xs : List (HeapElement α β))
    (n : Nat) (conf : Config β)
    (h : isSomeDataElement (heapLookup n (xs.map (toGenHeapElement conf)))) :
    isSomeDataElement (heapLookup n xs) := by
  change isSomeDataElement (heapLookup n (toGenHeapList conf xs)) at h
  simpa [toGenHeapList] using (isSomeDataElement_toGenHeapElement conf xs n).mp h

/-- HOL `MEM_heap_old` ([local]): a lookup below the current-generation start finds an
element of the old-generation segment. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "MEM_heap_old"]
theorem mem_heapOld {α β : Type} (n m i : Nat) (x : HeapElement α β)
    (heap heapOld heapCurrent heapRefs : List (HeapElement α β))
    (premise : heapSegment (n, m) heap = some (heapOld, heapCurrent, heapRefs) ∧
      n ≤ m ∧ i < n ∧ heapLookup i heap = some x) :
    x ∈ heapOld := by
  obtain ⟨segment, _ordered, below, found⟩ := premise
  obtain ⟨whole, firstLen, _, _⟩ :=
    heapSegment_imp heap n m heapOld heapCurrent heapRefs segment
  have hbelow : i < heapLength heapOld := by
    rw [firstLen]
    exact below
  have hlookup : heapLookup i heap = heapLookup i heapOld := by
    rw [← whole, List.append_assoc]
    exact heapLookup_append_left heapOld i (heapCurrent ++ heapRefs) hbelow
  rw [hlookup] at found
  exact heapLookup_mem heapOld i x found

/-- HOL `heap_lookup_old_IMP_ALT` ([local]): an old-generation object found before
collection is still found in the collected old segment. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_lookup_old_IMP_ALT"]
theorem heapLookup_old_alt {α β : Type} (ys : List (HeapElement α β))
    (conf : Config β) (roots : List (HeapAddress α)) (heap : List (HeapElement α β))
    (roots1 : List (HeapAddress α)) (state1 : GcState α β) (x : Nat)
    (premise : partialGc conf (roots, heap) = (roots1, state1) ∧
      genInv conf heap ∧ isSomeDataElement (heapLookup x heap) ∧
      x < conf.genStart) :
    isSomeDataElement (heapLookup x (state1.old ++ ys)) := by
  obtain ⟨run, invariant, someData, before⟩ := premise
  obtain ⟨children, len, data, found⟩ := someData
  exact ⟨children, len, data,
    heapLookup_old conf roots roots1 heap state1 x ys children len data run invariant found before⟩

/-- HOL `heap_lookup_refs_IMP_ALT` ([local]): a reference-region object is still found after
collection, with its size and payload preserved. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "heap_lookup_refs_IMP_ALT"]
theorem heapLookup_refs_alt {α β : Type} (conf : Config β) (roots : List (HeapAddress α))
    (heap : List (HeapElement α β)) (roots1 : List (HeapAddress α)) (state1 : GcState α β)
    (x : Nat)
    (premise : partialGc conf (roots, heap) = (roots1, state1) ∧
      genInv conf heap ∧ isSomeDataElement (heapLookup x heap) ∧
      heapLength (state1.old ++ state1.h1 ++ heapExpand state1.n) = conf.refsStart ∧
      conf.refsStart ≤ x) :
    isSomeDataElement
      (heapLookup x (state1.old ++ state1.h1 ++ heapExpand state1.n ++ state1.r1)) := by
  obtain ⟨run, invariant, someData, prefixSize, after⟩ := premise
  obtain ⟨children, len, data, found⟩ := someData
  obtain ⟨children1, refFound⟩ :=
    heapLookup_refs conf roots roots1 heap state1 x children len data run invariant found prefixSize
      after
  exact ⟨children1, len, data, refFound⟩

/-- Canonical-map witness for the `new_f_FDOM` parameter binder `f`. -/
theorem holFmapAsFiniteSupportParamWitness_newForwardMap_fdom_f
    (f : HolFiniteMapExact Nat Nat) (key : Nat) :
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    GcMapBroad.ofBroad (GcMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- HOL `new_f_FDOM` ([local]): the domain of the partial collector's forwarding
map. `FDOM` membership is defined lookup and the image under adding `gen_start`
is its explicit existential key form. Length note: HOL is 18 lines (1534-1551);
Lean is 55 lines (about 3.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "new_f_FDOM"
  (fmap_as_finite_support_parameters := [f])]
theorem newForwardMap_fdom {α β γ : Type} (f : HolFiniteMapExact Nat Nat) (conf : Config γ)
    (heap : List (HeapElement α β)) (x : Nat)
    (valid : ∀ i, f.lookup i ≠ none → isSomeDataElement (heapLookup (i + conf.genStart) heap)) :
    ((newForwardMap f conf heap).lookup x ≠ none) ↔
      (if x < conf.genStart ∨ conf.refsStart ≤ x then isSomeDataElement (heapLookup x heap)
        else ∃ k, f.lookup k ≠ none ∧ conf.genStart + k = x) := by
  have holdSplit : (x ∈ fOldPtrs conf heap) ↔
      (isSomeDataElement (heapLookup x heap) ∧ (x < conf.genStart ∨ conf.refsStart ≤ x)) := by
    simp [fOldPtrs]
  show newForwardLookup f.lookup conf heap x ≠ none ↔ _
  by_cases hold : x ∈ fOldPtrs conf heap
  · rw [ite_eq_left (holdSplit.mp hold).2]
    unfold newForwardLookup
    rw [ite_eq_left hold]
    exact ⟨fun _ => (holdSplit.mp hold).1, fun _ => Option.some_ne_none x⟩
  · unfold newForwardLookup
    rw [ite_eq_right hold]
    by_cases hge : conf.genStart ≤ x
    · rw [ite_eq_left hge]
      by_cases hrefs : conf.refsStart ≤ x
      · rw [ite_eq_left (Or.inr hrefs)]
        have hnone : f.lookup (x - conf.genStart) = none := by
          by_cases hs : f.lookup (x - conf.genStart) = none
          · exact hs
          · have hv := valid (x - conf.genStart) (by simp [hs])
            rw [Nat.sub_add_cancel hge] at hv
            exact absurd (holdSplit.mpr ⟨hv, Or.inr hrefs⟩) hold
        rw [hnone]
        exact ⟨fun h => absurd h (by simp),
          fun h => absurd h (fun hs => hold (holdSplit.mpr ⟨hs, Or.inr hrefs⟩))⟩
      · have hnotb : ¬ (x < conf.genStart ∨ conf.refsStart ≤ x) := by
          intro h
          rcases h with hlow | hr
          · omega
          · exact hrefs hr
        rw [ite_eq_right hnotb]
        have himage : (∃ k, f.lookup k ≠ none ∧ conf.genStart + k = x) ↔
            f.lookup (x - conf.genStart) ≠ none := by
          constructor
          · rintro ⟨k, hk, rfl⟩
            have sub : conf.genStart + k - conf.genStart = k := by omega
            simpa [sub] using hk
          · intro hx
            refine ⟨x - conf.genStart, ?_, by omega⟩
            simpa [Nat.add_sub_cancel' hge] using hx
        rw [himage]
        cases hf : f.lookup (x - conf.genStart) with
        | none => simp
        | some value => simp
    · rw [ite_eq_right hge]
      rw [ite_eq_left (Or.inl (by omega))]
      have hnot : ¬ isSomeDataElement (heapLookup x heap) := by
        intro hs
        exact hold (holdSplit.mpr ⟨hs, Or.inl (by omega)⟩)
      exact ⟨fun h => absurd h (by simp), fun h => absurd h hnot⟩

/-- Canonical-map witness for the `new_f_FAPPLY` parameter binder `f`. -/
theorem holFmapAsFiniteSupportParamWitness_newForwardMap_fapply_f
    (f : HolFiniteMapExact Nat Nat) (key : Nat) :
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    GcMapBroad.ofBroad (GcMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- HOL `new_f_FAPPLY` ([local]): applying the forwarding map, with HOL's total
`FAPPLY` rendered by `holFapply` on both maps. Length note: HOL is 19 lines
(1553-1571); Lean is 61 lines (about 3.2x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "new_f_FAPPLY"
  (fmap_as_finite_support_parameters := [f])]
theorem newForwardMap_fapply {α β γ : Type} (x : Nat) (f : HolFiniteMapExact Nat Nat)
    (conf : Config α) (heap : List (HeapElement β γ))
    (premise : (newForwardMap f conf heap).lookup x ≠ none ∧
      (∀ i, f.lookup i ≠ none →
        isSomeDataElement (heapLookup (i + conf.genStart) heap))) :
    holFapply (newForwardMap f conf heap) x =
      if x < conf.genStart ∨ conf.refsStart ≤ x then x
      else conf.genStart + holFapply f (x - conf.genStart) := by
  obtain ⟨defined, valid⟩ := premise
  have holdSplit : (x ∈ fOldPtrs conf heap) ↔
      (isSomeDataElement (heapLookup x heap) ∧ (x < conf.genStart ∨ conf.refsStart ≤ x)) := by
    simp [fOldPtrs]
  have hlook : (newForwardMap f conf heap).lookup x =
      some (if x < conf.genStart ∨ conf.refsStart ≤ x then x
        else conf.genStart + holFapply f (x - conf.genStart)) := by
    show newForwardLookup f.lookup conf heap x = _
    by_cases hold : x ∈ fOldPtrs conf heap
    · rw [ite_eq_left (holdSplit.mp hold).2]
      unfold newForwardLookup
      rw [ite_eq_left hold]
    · unfold newForwardLookup
      rw [ite_eq_right hold]
      by_cases hge : conf.genStart ≤ x
      · rw [ite_eq_left hge]
        by_cases hrefs : conf.refsStart ≤ x
        · have hsome : f.lookup (x - conf.genStart) ≠ none := by
            intro hnone
            apply defined
            change newForwardLookup f.lookup conf heap x = none
            unfold newForwardLookup
            rw [ite_eq_right hold, ite_eq_left hge]
            rw [hnone]
            rfl
          have hv := valid (x - conf.genStart) hsome
          rw [Nat.sub_add_cancel hge] at hv
          exact absurd (holdSplit.mpr ⟨hv, Or.inr hrefs⟩) hold
        · have hnotb : ¬ (x < conf.genStart ∨ conf.refsStart ≤ x) := by
            intro h
            rcases h with hlow | hr
            · omega
            · exact hrefs hr
          rw [ite_eq_right hnotb]
          have hsome : f.lookup (x - conf.genStart) ≠ none := by
            intro hnone
            apply defined
            change newForwardLookup f.lookup conf heap x = none
            unfold newForwardLookup
            rw [ite_eq_right hold, ite_eq_left hge]
            rw [hnone]
            rfl
          cases hf : f.lookup (x - conf.genStart) with
          | none => exact absurd hf hsome
          | some value => simp [hf, holFapply]
      · have hlow : x < conf.genStart := by omega
        rw [ite_eq_left (Or.inl hlow)]
        exfalso
        apply defined
        change newForwardLookup f.lookup conf heap x = none
        unfold newForwardLookup
        rw [ite_eq_right hold, ite_eq_right hge]
  simp [holFapply, hlook]

/-- HOL `MEM_to_gen_heap_IMP_MEM` ([local]): a pointer occurring in a translated data
element comes from a pointer inside the generation, with the translated address and value. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "MEM_to_gen_heap_IMP_MEM"]
theorem mem_toGenHeap_imp_mem {α β γ : Type}
    (heapCurrent : List (HeapElement α β))
    (xs : List (HeapAddress (DataSort (HeapAddress α) α))) (l : Nat) (d : β) (ptr : Nat)
    (u : DataSort (HeapAddress α) α) (conf : Config γ)
    (premise : .dataElement xs l d ∈ heapCurrent.map (toGenHeapElement conf) ∧
      .pointer ptr u ∈ xs) :
    ∃ xs' u' ptr', .dataElement xs' l d ∈ heapCurrent ∧ .pointer ptr' u' ∈ xs' ∧
      xs = xs'.map (toGenHeapAddress conf) ∧ ptr = ptr' - conf.genStart ∧ u = .real u' ∧
      ptr' < conf.refsStart ∧ conf.genStart ≤ ptr' := by
  obtain ⟨member, ptrMember⟩ := premise
  obtain ⟨element, elementMem, elementEq⟩ := List.mem_map.mp member
  cases element with
  | unused n => simp [toGenHeapElement] at elementEq
  | forwardPointer p a len => simp [toGenHeapElement] at elementEq
  | dataElement xs' l' d' =>
      simp only [toGenHeapElement] at elementEq
      injection elementEq with hxs hl hd
      obtain ⟨a, aMem, aEq⟩ := List.mem_map.mp (hxs ▸ ptrMember)
      cases a with
      | data d0 => simp [toGenHeapAddress] at aEq
      | pointer ptr' u' =>
          simp only [toGenHeapAddress] at aEq
          by_cases hlow : ptr' < conf.genStart
          · rw [ite_eq_left hlow] at aEq
            simp at aEq
          · by_cases hhigh : conf.refsStart ≤ ptr'
            · rw [ite_eq_right hlow, ite_eq_left hhigh] at aEq
              simp at aEq
            · rw [ite_eq_right hlow, ite_eq_right hhigh] at aEq
              injection aEq with hptr hu
              have hgen : conf.genStart ≤ ptr' := by omega
              have hhigh' : ptr' < conf.refsStart := by omega
              have elementMem' : .dataElement xs' l d ∈ heapCurrent := by
                rw [← hl, ← hd]
                exact elementMem
              exact ⟨xs', u', ptr', elementMem', aMem, hxs.symm, hptr.symm, hu.symm, hhigh',
                hgen⟩

/-- Flapjack helper: lookup at offset zero of a data-element head. -/
theorem heapLookup_dataElement_zero {α β : Type} (pointers : List (HeapAddress α)) (len : Nat)
    (payload : β) (tail : List (HeapElement α β)) :
    heapLookup 0 (.dataElement pointers len payload :: tail) =
      some (.dataElement pointers len payload) := by
  simp [heapLookup]

/-- Flapjack helper: lookup inside a data-element head finds nothing. -/
theorem heapLookup_dataElement_inside {α β : Type} (pointers : List (HeapAddress α)) (len : Nat)
    (payload : β) (tail : List (HeapElement α β)) (ptr : Nat) (hzero : ptr ≠ 0)
    (hinside : ptr < len + 1) :
    heapLookup ptr (.dataElement pointers len payload :: tail) = none := by
  simp [heapLookup, elLength, hzero, hinside]

/-- Flapjack helper: lookup past a data-element head continues in the tail. -/
theorem heapLookup_dataElement_step {α β : Type} (pointers : List (HeapAddress α)) (len : Nat)
    (payload : β) (tail : List (HeapElement α β)) (ptr : Nat) (hzero : ptr ≠ 0)
    (hinside : ¬ ptr < len + 1) :
    heapLookup ptr (.dataElement pointers len payload :: tail) =
      heapLookup (ptr - (len + 1)) tail := by
  simp [heapLookup, elLength, hzero, hinside]

/-- HOL `gc_move_ref_list_IMP` ([local]): moving the reference list preserves the generation
segments and reference lists, the heap length, and data-element lookups.
Length note: HOL is 29 lines; Lean is 64 lines plus 16 lines of untagged
helper proofs (3 declarations, including heapLookup_dataElement_inside) = 80
lines (about 2.8x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_ref_list_IMP"]
theorem gcMoveRefList_IMP {α β γ : Type} (conf : Config γ) (state : GcState α γ)
    (refs : List (HeapElement α β)) (state1 : GcState α γ) (refs1 : List (HeapElement α β))
    (run : gcMoveRefList conf state refs = (refs1, state1)) :
    state1.old = state.old ∧ state1.r1 = state.r1 ∧ state1.r2 = state.r2 ∧
      heapLength refs = heapLength refs1 ∧
      (∀ ptr, isSomeDataElement (heapLookup ptr refs) →
        isSomeDataElement (heapLookup ptr refs1)) := by
  induction refs generalizing state refs1 state1 with
  | nil =>
      simp only [gcMoveRefList, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      simp [heapLength]
  | cons head tail ih =>
      cases head with
      | unused n =>
          simp only [gcMoveRefList] at run
          simp only [Prod.mk.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          simp [heapLength]
      | forwardPointer p a len =>
          simp only [gcMoveRefList] at run
          simp only [Prod.mk.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          simp [heapLength]
      | dataElement pointers len payload =>
          simp only [gcMoveRefList] at run
          generalize headRun : gcMoveList conf state pointers = result at run
          obtain ⟨pointers1, middle⟩ := result
          generalize tailRun : gcMoveRefList conf middle tail = result at run
          obtain ⟨tail1, final⟩ := result
          simp only [Prod.mk.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          obtain ⟨_, hold, _, _, _, hr2, hr1⟩ :=
            gcMoveList_IMP pointers pointers1 state middle conf headRun
          obtain ⟨told, tr1, tr2, tlen, tailLookup⟩ :=
            ih (state := middle) (refs1 := tail1) (state1 := final) tailRun
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [told, hold]
          · rw [tr1, hr1]
          · rw [tr2, hr2]
          · have tlen' : (List.map elLength tail).sum = (List.map elLength tail1).sum := tlen
            simp only [heapLength, List.map_cons, List.sum_cons]
            rw [tlen']
            rfl
          · intro ptr hsome
            by_cases hinside : ptr < len + 1
            · have hz : ptr = 0 := by
                by_cases h0 : ptr = 0
                · exact h0
                · exfalso
                  have hnone :=
                    heapLookup_dataElement_inside pointers len payload tail ptr h0 hinside
                  rw [hnone] at hsome
                  simp [isSomeDataElement] at hsome
              rw [hz] at hsome ⊢
              rw [heapLookup_dataElement_zero]
              exact ⟨pointers1, len, payload, rfl⟩
            · have hzero : ptr ≠ 0 := by
                intro h
                rw [h] at hinside
                simp at hinside
              rw [heapLookup_dataElement_step pointers len payload tail ptr hzero hinside] at hsome
              rw [heapLookup_dataElement_step pointers1 len payload tail1 ptr hzero hinside]
              exact tailLookup _ hsome

/-- HOL `partial_gc_IMP` ([local]): a successful partial collection records the old
segment, preserves the reference-list size and the root count, and keeps every
data-element lookup of the reference segment.
Length note: HOL is 24 lines; Lean is 38 lines plus 79 lines of untagged
helper proofs (4 declarations, including similarData_elLength) = 117 lines
(about 4.9x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "partial_gc_IMP" 202]
theorem partialGc_IMP {α β : Type} (roots : List (HeapAddress α))
    (heap : List (HeapElement α β)) (roots1 : List (HeapAddress α))
    (state1 : GcState α β) (heapOld heapCurrent heapRefs : List (HeapElement α β))
    (conf : Config β)
    (premise : partialGc conf (roots, heap) = (roots1, state1) ∧
      heapSegment (conf.genStart, conf.refsStart) heap =
        some (heapOld, heapCurrent, heapRefs)) :
    state1.old = heapOld ∧ heapLength state1.r1 = heapLength heapRefs ∧
      roots.length = roots1.length ∧
      (∀ ptr, isSomeDataElement (heapLookup ptr heapRefs) →
        isSomeDataElement (heapLookup ptr state1.r1)) := by
  obtain ⟨run, segment⟩ := premise
  obtain ⟨oldEq, related⟩ :=
    partialGc_regions conf roots roots1 heap heapOld heapCurrent heapRefs state1 segment run
  have hmapGen : ∀ left right : List (HeapElement α β),
      List.Forall₂ (similarData conf) left right → left.map elLength = right.map elLength := by
    intro left
    induction left with
    | nil =>
        intro right hr
        cases hr with
        | nil => rfl
    | cons head tail ihl =>
        intro right hr
        cases hr with
        | cons hrel htail =>
            simp only [List.map_cons]
            rw [similarData_elLength conf _ _ hrel, ihl _ htail]
  have hmap := hmapGen heapRefs state1.r1 related
  have hlen : heapLength heapRefs = heapLength state1.r1 := by
    simp only [heapLength, hmap]
  refine ⟨oldEq, hlen.symm, ?_, ?_⟩
  · exact (partialGc_length conf roots roots1 heap state1 run).symm
  · intro ptr hsome
    obtain ⟨xs, len, payload, found⟩ := hsome
    obtain ⟨ys, foundRight⟩ :=
      heapLookup_similarShape conf heapRefs state1.r1 ptr xs len payload related found
    exact ⟨ys, len, payload, foundRight⟩

/-- HOL `RootsRefs` (`Inductive` block at `gen_gc_partialScript.sml:327`): a reference
heap paired with the roots it exposes. Tagged from the typed capture
`RootsRefs_typed`, which prints the six-rule conjunction with inferred types. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "RootsRefs"]
inductive RootsRefs {α β : Type} : List (HeapElement α β) → List (HeapAddress α) → Prop where
  | nil : RootsRefs [] []
  | pointer (ptrs : List (HeapAddress α)) (m : Nat) (b : β) (refs : List (HeapElement α β))
      (roots : List (HeapAddress α)) (ptr : Nat) (a : α) :
      RootsRefs (.dataElement ptrs m b :: refs) roots →
      RootsRefs (.dataElement (.pointer ptr a :: ptrs) m b :: refs) (.pointer ptr a :: roots)
  | data (ptrs : List (HeapAddress α)) (m : Nat) (b : β) (refs : List (HeapElement α β))
      (roots : List (HeapAddress α)) (a : α) :
      RootsRefs (.dataElement ptrs m b :: refs) roots →
      RootsRefs (.dataElement (.data a :: ptrs) m b :: refs) (.data a :: roots)
  | emptyDataElement (refs : List (HeapElement α β)) (roots : List (HeapAddress α)) (m : Nat)
      (b : β) :
      RootsRefs refs roots → RootsRefs (.dataElement [] m b :: refs) roots
  | unused (refs : List (HeapElement α β)) (roots : List (HeapAddress α)) (n : Nat) :
      RootsRefs refs roots → RootsRefs (.unused n :: refs) roots
  | forwardPointer (refs : List (HeapElement α β)) (roots : List (HeapAddress α)) (p : Nat)
      (a : α) (n : Nat) :
      RootsRefs refs roots → RootsRefs (.forwardPointer p a n :: refs) roots

/-- HOL `LENGTH_ADDR_MAP` ([local]): renaming addresses preserves the root count. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "LENGTH_ADDR_MAP"]
theorem length_addrMap {α : Type} (xs : List (HeapAddress α)) (f : Nat → Nat) :
    (addrMap f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      cases head
      all_goals simp [addrMap, ih]

/-- HOL `ptr_Real_lemma` ([local]): an in-generation pointer is translated to the shifted
address and the real value. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "ptr_Real_lemma"]
theorem ptr_real_lemma {α β : Type} (ys : List (HeapAddress α)) (ptr : Nat) (u : α)
    (conf : Config β)
    (premise : .pointer ptr u ∈ ys ∧ conf.genStart ≤ ptr ∧ ptr < conf.refsStart) :
    .pointer (ptr - conf.genStart) (.real u) ∈ ys.map (toGenHeapAddress conf) := by
  obtain ⟨member, low, high⟩ := premise
  have hmap : toGenHeapAddress conf (.pointer ptr u) =
      .pointer (ptr - conf.genStart) (.real u) := by
    simp only [toGenHeapAddress]
    rw [ite_eq_right (Nat.not_lt.mpr low), ite_eq_right (Nat.not_le.mpr high)]
  exact List.mem_map.mpr ⟨.pointer ptr u, member, hmap⟩

/-- HOL `MEM_to_gen_roots_IMP_MEM` ([local]): a pointer in the translated roots comes from
an in-generation pointer of the source roots. -/
theorem mem_toGenRoots_imp_mem {α β : Type} (conf : Config β) (ptr : Nat)
    (u : DataSort (HeapAddress α) α) (roots : List (HeapAddress α))
    (member : .pointer ptr u ∈ toGenRoots conf roots) :
    ∃ ptr' u', .pointer ptr' u' ∈ roots ∧ ptr = ptr' - conf.genStart ∧ u = .real u' ∧
      conf.genStart ≤ ptr' ∧ ptr' < conf.refsStart := by
  obtain ⟨a, aMem, aEq⟩ := List.mem_map.mp member
  cases a with
  | data d => simp [toGenHeapAddress] at aEq
  | pointer ptr' u' =>
      simp only [toGenHeapAddress] at aEq
      by_cases hlow : ptr' < conf.genStart
      · rw [ite_eq_left hlow] at aEq
        simp at aEq
      · by_cases hhigh : conf.refsStart ≤ ptr'
        · rw [ite_eq_right hlow, ite_eq_left hhigh] at aEq
          simp at aEq
        · rw [ite_eq_right hlow, ite_eq_right hhigh] at aEq
          injection aEq with hptr hu
          have hgen : conf.genStart ≤ ptr' := by omega
          have hhigh' : ptr' < conf.refsStart := by omega
          exact ⟨ptr', u', aMem, hptr.symm, hu.symm, hgen, hhigh'⟩

/-- HOL `MEM_refs_to_roots_IMP_MEM` ([local]): a pointer in the extracted reference roots
comes from a pointer list of some reference data element. -/
theorem mem_refsToRoots_imp_mem {α β : Type} (conf : Config β) (ptr : Nat)
    (u : DataSort (HeapAddress α) α) (heapRefs : List (HeapElement α β))
    (member : .pointer ptr u ∈ refsToRoots conf heapRefs) :
    ∃ xs l d ptr' u', .dataElement xs l d ∈ heapRefs ∧ .pointer ptr' u' ∈ xs ∧
      ptr = ptr' - conf.genStart ∧ u = .real u' ∧ conf.genStart ≤ ptr' ∧
      ptr' < conf.refsStart := by
  induction heapRefs with
  | nil => simp [refsToRoots] at member
  | cons head tail ih =>
      cases head with
      | unused n =>
          simp only [refsToRoots] at member
          obtain ⟨xs, l, d, ptr', u', dMem, pMem, hptr, hu, hgen, hhigh⟩ := ih member
          exact ⟨xs, l, d, ptr', u', by simp [dMem], pMem, hptr, hu, hgen, hhigh⟩
      | forwardPointer p a len =>
          simp only [refsToRoots] at member
          obtain ⟨xs, l, d, ptr', u', dMem, pMem, hptr, hu, hgen, hhigh⟩ := ih member
          exact ⟨xs, l, d, ptr', u', by simp [dMem], pMem, hptr, hu, hgen, hhigh⟩
      | dataElement ptrs len payload =>
          simp only [refsToRoots] at member
          rcases List.mem_append.mp member with hhead | htail
          · obtain ⟨a, aMem, aEq⟩ := List.mem_map.mp hhead
            cases a with
            | data d => simp [toGenHeapAddress] at aEq
            | pointer ptr' u' =>
                simp only [toGenHeapAddress] at aEq
                by_cases hlow : ptr' < conf.genStart
                · rw [ite_eq_left hlow] at aEq
                  simp at aEq
                · by_cases hhigh : conf.refsStart ≤ ptr'
                  · rw [ite_eq_right hlow, ite_eq_left hhigh] at aEq
                    simp at aEq
                  · rw [ite_eq_right hlow, ite_eq_right hhigh] at aEq
                    injection aEq with hptr hu
                    have hgen : conf.genStart ≤ ptr' := by omega
                    have hhigh' : ptr' < conf.refsStart := by omega
                    exact ⟨ptrs, len, payload, ptr', u', by simp, aMem, hptr.symm, hu.symm, hgen,
                      hhigh'⟩
          · obtain ⟨xs, l, d, ptr', u', dMem, pMem, hptr, hu, hgen, hhigh⟩ := ih htail
            exact ⟨xs, l, d, ptr', u', by simp [dMem], pMem, hptr, hu, hgen, hhigh⟩

/-- HOL `gc_move_ref_list_isSomeDataElement` ([local]): the lookup-preservation conjunct of
`gc_move_ref_list_IMP`, stated separately. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml"
  "gc_move_ref_list_isSomeDataElement"]
theorem gcMoveRefList_isSomeDataElement {α β γ : Type}
    (refs : List (HeapElement α β)) (ptr : Nat) (state : GcState α γ)
    (state1 : GcState α γ) (refs1 : List (HeapElement α β)) (conf : Config γ)
    (premise : gcMoveRefList conf state refs = (refs1, state1) ∧
      isSomeDataElement (heapLookup ptr refs)) :
    isSomeDataElement (heapLookup ptr refs1) := by
  obtain ⟨run, someData⟩ := premise
  exact (gcMoveRefList_IMP conf state refs state1 refs1 run).2.2.2.2 ptr someData

/-- Flapjack helper: the free-space expansion never contains a data element. -/
theorem not_isSomeData_heapExpand {α β : Type} (n k : Nat) :
    ¬ isSomeDataElement (heapLookup k (heapExpand (α := α) (β := β) n)) := by
  intro h
  obtain ⟨xs, len, d, hd⟩ := h
  cases n with
  | zero => simp [heapExpand, heapLookup] at hd
  | succ m =>
      have hexp : heapExpand (α := α) (β := β) (m + 1) = [.unused m] := by
        simp [heapExpand]
      rw [hexp] at hd
      by_cases hk : k = 0
      · rw [hk] at hd
        simp [heapLookup] at hd
      · simp [heapLookup, hk] at hd

/-- HOL `isSomeData_to_gen_heap_IMP_isSomeData` ([local]): a data element found in the
translated heap prefix is found in the source prefix.
Length note: HOL is 19 lines; Lean is 24 lines plus 14 lines of untagged
helper proofs (1 declaration, including not_isSomeData_heapExpand) = 38 lines
(about 2.0x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml"
  "isSomeData_to_gen_heap_IMP_isSomeData"]
theorem isSomeData_toGenHeap_imp_isSomeData {α β γ δ ε : Type}
    (heap : List (HeapElement α β)) (ptr : Nat) (conf : Config γ)
    (state1 : GcState δ ε)
    (someData : isSomeDataElement
      (heapLookup ptr (toGenHeapList conf heap ++ heapExpand state1.n))) :
    isSomeDataElement (heapLookup ptr (heap ++ heapExpand state1.n)) := by
  have hlen : heapLength (toGenHeapList conf heap) = heapLength heap :=
    heapLength_toGenHeapList conf heap
  rw [GenGc.heapLookup_append] at someData
  rw [GenGc.heapLookup_append]
  by_cases hinside : ptr < heapLength heap
  · rw [ite_eq_left hinside]
    have hinsideT : ptr < heapLength (toGenHeapList conf heap) := by
      rw [hlen]
      exact hinside
    rw [ite_eq_left hinsideT] at someData
    simpa [toGenHeapList] using (isSomeDataElement_toGenHeapElement conf heap ptr).mp someData
  · rw [ite_eq_right hinside]
    have houtsideT : ¬ ptr < heapLength (toGenHeapList conf heap) := by
      rw [hlen]
      exact hinside
    rw [ite_eq_right houtsideT] at someData
    rw [hlen] at someData
    exact absurd someData (not_isSomeData_heapExpand state1.n (ptr - heapLength heap))

/-- HOL `partial_gc_refs_isSomeDataElement_isSomeDataElement` ([local]): the lookup-preservation
conjunct of `partial_gc_IMP`, stated separately. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml"
  "partial_gc_refs_isSomeDataElement_isSomeDataElement"]
theorem partialGc_refs_isSomeDataElement {α β : Type} (ptr : Nat)
    (heap : List (HeapElement α β)) (state1 : GcState α β)
    (heapCurrent heapRefs : List (HeapElement α β)) (conf : Config β)
    (roots roots1 : List (HeapAddress α))
    (premise : partialGc conf (roots, heap) = (roots1, state1) ∧
      heapSegment (conf.genStart, conf.refsStart) heap =
        some (state1.old, heapCurrent, heapRefs) ∧
      isSomeDataElement (heapLookup ptr heapRefs)) :
    isSomeDataElement (heapLookup ptr state1.r1) := by
  obtain ⟨run, segment, someData⟩ := premise
  exact (partialGc_IMP roots heap roots1 state1 state1.old heapCurrent heapRefs conf
    ⟨run, segment⟩).2.2.2 ptr someData

/-- Canonical-map witness for the `new_f_old_parts` parameter binder `f`. -/
theorem holFmapAsFiniteSupportParamWitness_newForwardMap_oldParts_f
    (f : HolFiniteMapExact Nat Nat) (key : Nat) :
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    GcMapBroad.ofBroad (GcMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- HOL `new_f_old_parts` ([local]): outside the collected generation the forwarding map
returns the address unchanged. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "new_f_old_parts"
  (fmap_as_finite_support_parameters := [f])]
theorem newForwardMap_oldParts {α β γ : Type} (n : Nat)
    (f : HolFiniteMapExact Nat Nat) (conf : Config α) (heap : List (HeapElement β γ))
    (premise : (newForwardMap f conf heap).lookup n ≠ none ∧
      (∀ i, f.lookup i ≠ none →
        isSomeDataElement (heapLookup (i + conf.genStart) heap)) ∧
      (n < conf.genStart ∨ conf.refsStart ≤ n)) :
    holFapply (newForwardMap f conf heap) n = n := by
  obtain ⟨defined, valid, outside⟩ := premise
  have hf := newForwardMap_fapply n f conf heap ⟨defined, valid⟩
  simpa [outside] using hf

/-- HOL `gc_move_with_refs` ([local]): moving a root commutes with replacing the reference
list. Length note: HOL is 9 lines (1053-1061); Lean is 19 lines (about 2.1x,
disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_with_refs"]
theorem gcMove_with_refs {α β : Type} (l : HeapAddress α)
    (conf : Config β) (state : GcState α β) (refs : List (HeapElement α β)) :
    gcMove conf { state with r1 := refs } l =
      (let (xs, s) := gcMove conf state l
       (xs, { s with r1 := refs })) := by
  cases l with
  | data d => rfl
  | pointer ptr d =>
      simp only [gcMove]
      by_cases hout : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
      · simp only [hout, ite_true]
      · simp only [hout, ite_false]
        cases hl : heapLookup ptr state.heap with
        | none => rfl
        | some element =>
            cases element with
            | unused n => rfl
            | forwardPointer p a len => rfl
            | dataElement xs len payload => rfl

/-- HOL `gc_move_with_refs'` ([local]): the same commutation with both reference fields
replaced. -/
theorem gcMove_with_refs' {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) (l : HeapAddress α) :
    gcMove conf { state with r2 := [], r1 := refs } l =
      (let (xs, s) := gcMove conf state l
       (xs, { s with r2 := [], r1 := refs })) := by
  cases l with
  | data d => rfl
  | pointer ptr d =>
      simp only [gcMove]
      by_cases hout : ptr < conf.genStart ∨ conf.refsStart ≤ ptr
      · simp only [hout, ite_true]
      · simp only [hout, ite_false]
        cases hl : heapLookup ptr state.heap with
        | none => rfl
        | some element =>
            cases element with
            | unused n => rfl
            | forwardPointer p a len => rfl
            | dataElement xs len payload => rfl

/-- HOL `gc_move_list_with_refs` ([local]): moving a root list commutes with replacing
the reference list. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_list_with_refs"]
theorem gcMoveList_with_refs {α β : Type} (l : List (HeapAddress α))
    (state : GcState α β) (conf : Config β) (refs : List (HeapElement α β)) :
    gcMoveList conf { state with r1 := refs } l =
      (let (xs, s) := gcMoveList conf state l
       (xs, { s with r1 := refs })) := by
  induction l generalizing state with
  | nil => rfl
  | cons root roots ih =>
      simp only [gcMoveList]
      rw [gcMove_with_refs, ih]

/-- HOL `gc_move_list_with_refs'` ([local]): the same commutation with both reference
fields replaced. -/
theorem gcMoveList_with_refs' {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) (l : List (HeapAddress α)) :
    gcMoveList conf { state with r2 := [], r1 := refs } l =
      (let (xs, s) := gcMoveList conf state l
       (xs, { s with r2 := [], r1 := refs })) := by
  induction l generalizing state with
  | nil => rfl
  | cons root roots ih =>
      simp only [gcMoveList]
      rw [gcMove_with_refs']
      rw [ih]

/-- Flapjack helper: every translated pointer of a reference data element occurs in the
extracted reference roots. -/
theorem mem_refsToRoots_of_dataElement {α β γ : Type} (conf : Config γ)
    (refs : List (HeapElement α β)) (xs : List (HeapAddress α)) (l : Nat) (d : β)
    (dataMem : .dataElement xs l d ∈ refs) :
    ∀ a ∈ xs.map (toGenHeapAddress conf), a ∈ refsToRoots conf refs := by
  induction refs with
  | nil => simp at dataMem
  | cons head tail ih =>
      cases head with
      | unused n =>
          simp only [refsToRoots]
          exact ih (by simpa using dataMem)
      | forwardPointer p a len =>
          simp only [refsToRoots]
          exact ih (by simpa using dataMem)
      | dataElement ptrs len payload =>
          simp only [refsToRoots]
          rcases List.mem_cons.mp dataMem with hhead | htail
          · cases hhead
            intro a ha
            exact List.mem_append.mpr (Or.inl ha)
          · intro a ha
            exact List.mem_append.mpr (Or.inr (ih htail a ha))

/-- HOL `refs_root_IMP_isSomeData` ([local]): an in-generation pointer of a reference
data element names a data element of the copied heap. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "refs_root_IMP_isSomeData"]
theorem refs_root_imp_isSomeData {α β γ δ : Type} (state1 : GcState α β)
    (conf : Config β) (refs : List (HeapElement γ δ)) (xs : List (HeapAddress γ))
    (l : Nat) (d : δ) (ptr : Nat) (u : γ)
    (premise : .dataElement xs l d ∈ refs ∧ .pointer ptr u ∈ xs ∧
      rootsOk (refsToRoots conf refs)
        (toGenHeapList conf state1.h1 ++ heapExpand state1.n) ∧
      ptr < conf.refsStart ∧ ¬ ptr < conf.genStart) :
    isSomeDataElement (heapLookup (ptr - conf.genStart) (state1.h1 ++ heapExpand state1.n)) := by
  obtain ⟨dataMem, ptrMem, rootsOkH, high, low⟩ := premise
  have htrans : .pointer (ptr - conf.genStart) (.real u) ∈ xs.map (toGenHeapAddress conf) :=
    ptr_real_lemma xs ptr u conf ⟨ptrMem, by omega, high⟩
  have hmember : .pointer (ptr - conf.genStart) (.real u) ∈ refsToRoots conf refs :=
    mem_refsToRoots_of_dataElement conf refs xs l d dataMem _ htrans
  obtain ⟨ys, len', payload', hlookup⟩ := rootsOkH _ _ hmember
  exact isSomeData_toGenHeap_imp_isSomeData state1.h1 (ptr - conf.genStart) conf state1
    ⟨ys, len', payload', hlookup⟩

/-- HOL `IMP_gen_inv` ([local]): heap validity together with the generation constraints
implies the collector invariant. -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "IMP_gen_inv"]
theorem imp_genInv {α β : Type} (heap : List (HeapElement α β)) (conf : Config β)
    (premise : heapOk heap conf.limit ∧ heapGenOk heap conf) :
    genInv conf heap := by
  obtain ⟨ok, genOk⟩ := premise
  obtain ⟨_, noForward, _⟩ := ok
  obtain ⟨old, current, refs, lower, upper, dataOld, dataRefs, segment, ptrBound, nonRefOld,
    nonRefCurrent, refRefs⟩ := genOk
  refine ⟨lower, upper, old, current, refs, segment.symm, ?_, ?_, dataRefs, ?_, dataOld, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro e he
    cases e with
    | unused n => rfl
    | forwardPointer p a len => rfl
    | dataElement xs len payload =>
        simp only [heapElementIsRef]
        rw [nonRefOld xs len payload he]
  · rw [List.forall_iff_forall_mem]
    intro e he
    cases e with
    | unused n => rfl
    | forwardPointer p a len => rfl
    | dataElement xs len payload =>
        simp only [heapElementIsRef]
        rw [nonRefCurrent xs len payload he]
  · intro n a len hmem
    have hfilter : .forwardPointer n a len ∈ heap.filter isForwardPointer := by
      rw [List.mem_filter]
      exact ⟨hmem, by simp [isForwardPointer]⟩
    rw [noForward] at hfilter
    simp at hfilter
  · intro xs len payload ptr value hmem
    exact ptrBound ptr xs len payload value hmem

/-- HOL `gc_move_data_with_refs` ([local]): scanning the copied data commutes with replacing
the reference list. Length note: HOL is 12 lines (1098-1109); Lean is 49 lines
(about 4.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "gc_move_data_with_refs"]
theorem gcMoveData_with_refs {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) :
    gcMoveData conf { state with r1 := refs } = { gcMoveData conf state with r1 := refs } := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty =>
      unfold gcMoveData
      simp only [empty]
  | case2 state head tail heap over =>
      unfold gcMoveData
      simp only [heap, over, ↓reduceIte]
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
      have hmoveRefs : gcMoveList conf
          { old := state.old, h1 := state.h1,
            h2 := HeapElement.dataElement roots len payload :: tail,
            r4 := state.r4, r3 := state.r3, r2 := state.r2, r1 := refs, a := state.a,
            n := state.n, ok := state.ok, heap := state.heap, heap0 := state.heap0 } roots =
          (roots1, { middle with r1 := refs }) := by
        have hlist := gcMoveList_with_refs roots state conf refs
        rw [move] at hlist
        rw [heap] at hlist
        simpa using hlist
      unfold gcMoveData
      simp only [heap, bounded, ↓reduceIte, move, hmoveRefs]
      set next : GcState α β :=
        { old := middle.old, h1 := middle.h1 ++ [HeapElement.dataElement roots1 len payload],
          h2 := List.drop 1 middle.h2, r4 := middle.r4, r3 := middle.r3, r2 := middle.r2,
          r1 := middle.r1, a := middle.a, n := middle.n, ok := flag, heap := middle.heap,
          heap0 := middle.heap0 } with hnext
      have hstate :
          ({ old := middle.old,
              h1 := middle.h1 ++ [HeapElement.dataElement roots1 len payload],
              h2 := List.drop 1 middle.h2, r4 := middle.r4, r3 := middle.r3,
              r2 := middle.r2, r1 := refs, a := middle.a, n := middle.n, ok := flag,
              heap := middle.heap, heap0 := middle.heap0 } : GcState α β) =
            { next with r1 := refs } := by
        rw [hnext]
      rw [hstate]
      exact ih
  | case4 state head tail heap other =>
      cases head with
      | unused n =>
          unfold gcMoveData
          simp only [heap, other, ↓reduceIte]
      | forwardPointer p a len =>
          unfold gcMoveData
          simp only [heap, other, ↓reduceIte]
      | dataElement xs len payload =>
          simp_all

/-- HOL `gc_move_data_with_refs'` ([local]): the same commutation with both reference
fields replaced. -/
theorem gcMoveData_with_refs' {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) :
    gcMoveData conf { state with r2 := [], r1 := refs } =
      { gcMoveData conf state with r2 := [], r1 := refs } := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty =>
      unfold gcMoveData
      simp only [empty]
  | case2 state head tail heap over =>
      unfold gcMoveData
      simp only [heap, over, ↓reduceIte]
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
      have hmoveRefs : gcMoveList conf
          { old := state.old, h1 := state.h1,
            h2 := HeapElement.dataElement roots len payload :: tail,
            r4 := state.r4, r3 := state.r3, r2 := [], r1 := refs, a := state.a,
            n := state.n, ok := state.ok, heap := state.heap, heap0 := state.heap0 } roots =
          (roots1, { middle with r2 := [], r1 := refs }) := by
        have hlist := gcMoveList_with_refs' conf state refs roots
        rw [move] at hlist
        rw [heap] at hlist
        simpa using hlist
      unfold gcMoveData
      simp only [heap, bounded, ↓reduceIte, move, hmoveRefs]
      set next : GcState α β :=
        { old := middle.old, h1 := middle.h1 ++ [HeapElement.dataElement roots1 len payload],
          h2 := List.drop 1 middle.h2, r4 := middle.r4, r3 := middle.r3, r2 := middle.r2,
          r1 := middle.r1, a := middle.a, n := middle.n, ok := flag, heap := middle.heap,
          heap0 := middle.heap0 } with hnext
      have hstate :
          ({ old := middle.old,
              h1 := middle.h1 ++ [HeapElement.dataElement roots1 len payload],
              h2 := List.drop 1 middle.h2, r4 := middle.r4, r3 := middle.r3,
              r2 := [], r1 := refs, a := middle.a, n := middle.n, ok := flag,
              heap := middle.heap, heap0 := middle.heap0 } : GcState α β) =
            { next with r2 := [], r1 := refs } := by
        rw [hnext]
      rw [hstate]
      exact ih
  | case4 state head tail heap other =>
      cases head with
      | unused n =>
          unfold gcMoveData
          simp only [heap, other, ↓reduceIte]
      | forwardPointer p a len =>
          unfold gcMoveData
          simp only [heap, other, ↓reduceIte]
      | dataElement xs len payload =>
          simp_all

/-! ## Address translation for the forwarding-map lookup

The lemmas below are Flapjack proof infrastructure for the HOL theorem
`heap_lookup_by_f_isSomeData_lemma`: they recognise translated addresses, and
evaluate the forwarding map at the two kinds of address it treats differently.
-/

/-- The translated address of a pointer inside the collected generation. -/
theorem toGenHeapAddress_gen {α β : Type} (conf : Config β) (p : Nat) (v : α)
    (low : conf.genStart ≤ p) (high : p < conf.refsStart) :
    toGenHeapAddress conf (.pointer p v) = .pointer (p - conf.genStart) (.real v) := by
  simp only [toGenHeapAddress]
  rw [ite_eq_right (Nat.not_lt.mpr low), ite_eq_right (Nat.not_le.mpr high)]

/-- The translated address of a pointer outside the collected generation. -/
theorem toGenHeapAddress_out {α β : Type} (conf : Config β) (p : Nat) (v : α)
    (out : p < conf.genStart ∨ conf.refsStart ≤ p) :
    toGenHeapAddress conf (.pointer p v) = .data (.protectedValue (.pointer p v)) := by
  simp only [toGenHeapAddress]
  by_cases hlow : p < conf.genStart
  · rw [ite_eq_left hlow]
  · rw [ite_eq_right hlow]
    rcases out with h | h
    · exact absurd h hlow
    · rw [ite_eq_left h]

/-- Translated addresses of data payloads are recognisable. -/
theorem toGenHeapAddress_data_real_inv {α β : Type} (conf : Config β) (q : HeapAddress α) (a : α)
    (h : toGenHeapAddress conf q = .data (.real a)) : q = .data a := by
  cases q with
  | data a' =>
    simp only [toGenHeapAddress] at h
    injection h with h1
    injection h1 with h2
    rw [h2]
  | pointer p v =>
    by_cases out : p < conf.genStart ∨ conf.refsStart ≤ p
    · rw [toGenHeapAddress_out conf p v out] at h
      injection h with h1
      nomatch h1
    · have low : conf.genStart ≤ p := Nat.le_of_not_lt (fun hlt => out (Or.inl hlt))
      have high : p < conf.refsStart := Nat.lt_of_not_le (fun hle => out (Or.inr hle))
      rw [toGenHeapAddress_gen conf p v low high] at h
      nomatch h

/-- Translated addresses of protected pointers are recognisable. -/
theorem toGenHeapAddress_data_protected_inv {α β : Type} (conf : Config β)
    (q : HeapAddress α) (p : Nat) (v : α)
    (h : toGenHeapAddress conf q = .data (.protectedValue (.pointer p v))) :
    q = .pointer p v := by
  cases q with
  | data a' =>
    simp only [toGenHeapAddress] at h
    injection h with h1
    nomatch h1
  | pointer p' v' =>
    by_cases out : p' < conf.genStart ∨ conf.refsStart ≤ p'
    · rw [toGenHeapAddress_out conf p' v' out] at h
      injection h with h1
      injection h1
    · have low : conf.genStart ≤ p' := Nat.le_of_not_lt (fun hlt => out (Or.inl hlt))
      have high : p' < conf.refsStart := Nat.lt_of_not_le (fun hle => out (Or.inr hle))
      rw [toGenHeapAddress_gen conf p' v' low high] at h
      nomatch h

/-- Translated addresses of generation-local pointers are recognisable. -/
theorem toGenHeapAddress_pointer_inv {α β : Type} (conf : Config β) (q : HeapAddress α)
    (w : Nat) (v : α) (h : toGenHeapAddress conf q = .pointer w (.real v)) :
    ∃ a, q = .pointer a v ∧ conf.genStart ≤ a ∧ a < conf.refsStart ∧ a - conf.genStart = w := by
  cases q with
  | data a' =>
    simp only [toGenHeapAddress] at h
    nomatch h
  | pointer p v' =>
    by_cases out : p < conf.genStart ∨ conf.refsStart ≤ p
    · rw [toGenHeapAddress_out conf p v' out] at h
      nomatch h
    · have low : conf.genStart ≤ p := Nat.le_of_not_lt (fun hlt => out (Or.inl hlt))
      have high : p < conf.refsStart := Nat.lt_of_not_le (fun hle => out (Or.inr hle))
      rw [toGenHeapAddress_gen conf p v' low high] at h
      injection h with h1 h2
      injection h2 with h3
      refine ⟨p, ?_, low, high, h1⟩
      rw [h3]

/-- Translating the expanded region leaves it unchanged. -/
theorem map_toGenHeapElement_heapExpand {α β γ : Type} (conf : Config γ) (n : Nat) :
    (heapExpand (α := α) (β := β) n).map (toGenHeapElement conf) =
      heapExpand (α := DataSort (HeapAddress α) α) (β := β) n := by
  simp only [heapExpand]
  split
  · rfl
  · simp [toGenHeapElement]

/-- The expanded region has the same total length in every element type. -/
theorem heapLength_heapExpand_eq {α β α' β' : Type} (n : Nat) :
    heapLength (heapExpand (α := α) (β := β) n) =
      heapLength (heapExpand (α := α') (β := β') n) := by
  simp only [heapExpand]
  split
  · rfl
  · simp [heapLength, elLength]

/-- The forwarding map keeps addresses that name data outside the collected
generation. -/
theorem newForwardMap_atOldPtr {α β γ : Type} (f : HolFiniteMapExact Nat Nat)
    (conf : Config γ) (heap : List (HeapElement α β)) (p : Nat)
    (old : p ∈ fOldPtrs conf heap) :
    (newForwardMap f conf heap).lookup p = some p := by
  show newForwardLookup f.lookup conf heap p = some p
  unfold newForwardLookup
  rw [ite_eq_left old]

/-- The forwarding map renames an address inside the collected generation. -/
theorem newForwardMap_atGenPtr {α β γ : Type} (f : HolFiniteMapExact Nat Nat)
    (conf : Config γ) (heap : List (HeapElement α β)) (p : Nat)
    (low : conf.genStart ≤ p) (high : p < conf.refsStart) :
    (newForwardMap f conf heap).lookup p =
      (f.lookup (p - conf.genStart)).map (conf.genStart + ·) := by
  have hold : p ∉ fOldPtrs conf heap := by
    intro member
    simp [fOldPtrs] at member
    omega
  show newForwardLookup f.lookup conf heap p = _
  unfold newForwardLookup
  rw [ite_eq_right hold, ite_eq_left low]

/-- The forwarding map renames an in-generation address whose image is defined. -/
theorem newForwardMap_atGenPtr_getD {α β γ : Type} (f : HolFiniteMapExact Nat Nat)
    (conf : Config γ) (heap : List (HeapElement α β)) (p : Nat)
    (low : conf.genStart ≤ p) (high : p < conf.refsStart)
    (some' : f.lookup (p - conf.genStart) ≠ none) :
    (newForwardMap f conf heap).lookup p =
      some (conf.genStart + (f.lookup (p - conf.genStart)).getD 0) := by
  rw [newForwardMap_atGenPtr f conf heap p low high]
  cases hf : f.lookup (p - conf.genStart) with
  | none => exact absurd hf some'
  | some v => rfl

/-- Renaming a pointer list by the new forwarding map recovers the source
pointer list from its translated, renamed image. -/
theorem addrMap_newForwardMap {α β γ : Type} (f : HolFiniteMapExact Nat Nat)
    (conf : Config γ) (heap : List (HeapElement α β)) (xs ptrs : List (HeapAddress α))
    (trans : ptrs.map (toGenHeapAddress conf) =
      addrMap (holFapply f) (toGenRoots conf xs))
    (someData : ∀ u ptr, .pointer ptr u ∈ xs → isSomeDataElement (heapLookup ptr heap))
    (inDom : ∀ ptr u, .pointer ptr u ∈ toGenRoots conf xs → f.lookup ptr ≠ none) :
    addrMap (holFapply (newForwardMap f conf heap)) xs = ptrs := by
  induction xs generalizing ptrs with
  | nil =>
    cases ptrs with
    | nil => rfl
    | cons q qs =>
      have hl : qs.length + 1 = 0 := by
        have h := congrArg List.length trans
        simp only [toGenRoots, List.map_cons, List.map_nil, List.length_cons,
          List.length_nil, List.length_map, addrMap] at h
        exact h
      exact absurd hl (by omega)
  | cons head tail ih =>
    cases ptrs with
    | nil =>
      have hl : 0 = (toGenRoots conf (head :: tail)).length := by
        have h := congrArg List.length trans
        simp only [List.map_nil, List.length_nil, ← addrMap_length, toGenRoots] at h
        exact h
      simp [toGenRoots] at hl
    | cons q qs =>
      have htrans : toGenHeapAddress conf q :: qs.map (toGenHeapAddress conf) =
          addrMap (holFapply f) (toGenRoots conf (head :: tail)) := by
        simpa using trans
      have someDataTail : ∀ u ptr, .pointer ptr u ∈ tail →
          isSomeDataElement (heapLookup ptr heap) := by
        intro u ptr member
        exact someData u ptr (List.mem_cons.mpr (Or.inr member))
      have inDomTail : ∀ ptr u, .pointer ptr u ∈ toGenRoots conf tail →
          f.lookup ptr ≠ none := by
        intro ptr u member
        exact inDom ptr u (List.mem_cons.mpr (Or.inr member))
      cases head with
      | data a =>
        simp only [toGenRoots, List.map_cons, toGenHeapAddress, addrMap] at htrans
        injection htrans with hq hrest
        have hq' : q = .data a := toGenHeapAddress_data_real_inv conf q a hq
        have ih' := ih qs hrest someDataTail inDomTail
        simp [addrMap, hq', ih']
      | pointer p v =>
        by_cases out : p < conf.genStart ∨ conf.refsStart ≤ p
        · simp only [toGenRoots, List.map_cons] at htrans
          rw [toGenHeapAddress_out conf p v out] at htrans
          simp only [addrMap] at htrans
          injection htrans with hq hrest
          have hq' : q = .pointer p v := toGenHeapAddress_data_protected_inv conf q p v hq
          have hold : p ∈ fOldPtrs conf heap := ⟨someData v p (by simp), out⟩
          have hp : holFapply (newForwardMap f conf heap) p = p :=
            holFapply_of_lookup (newForwardMap_atOldPtr f conf heap p hold)
          have ih' := ih qs hrest someDataTail inDomTail
          simp [addrMap, hq', hp, ih']
        · have low : conf.genStart ≤ p := Nat.le_of_not_lt (fun hlt => out (Or.inl hlt))
          have high : p < conf.refsStart := Nat.lt_of_not_le (fun hle => out (Or.inr hle))
          have hmember : .pointer (p - conf.genStart) (.real v) ∈
              toGenRoots conf (.pointer p v :: tail) := by
            simpa [toGenRoots] using
              ptr_real_lemma (.pointer p v :: tail) p v conf ⟨by simp, low, high⟩
          have hsome : f.lookup (p - conf.genStart) ≠ none := inDom _ _ hmember
          simp only [toGenRoots, List.map_cons] at htrans
          rw [toGenHeapAddress_gen conf p v low high] at htrans
          simp only [addrMap] at htrans
          injection htrans with hq hrest
          obtain ⟨a, hq', alow, _ahigh, adiff⟩ :=
            toGenHeapAddress_pointer_inv conf q _ v hq
          cases hf : f.lookup (p - conf.genStart) with
          | none => exact absurd hf hsome
          | some value =>
            have hval : holFapply f (p - conf.genStart) = value :=
              holFapply_of_lookup hf
            have hadiff : a - conf.genStart = value := by
              rw [hval] at adiff
              exact adiff
            have hlook := newForwardMap_atGenPtr_getD f conf heap p low high hsome
            rw [hf] at hlook
            simp only [Option.getD_some] at hlook
            have hadd : conf.genStart + value = a := by omega
            rw [hadd] at hlook
            have hp : holFapply (newForwardMap f conf heap) p = a :=
              holFapply_of_lookup hlook
            have ih' := ih qs hrest someDataTail inDomTail
            simp [addrMap, hq', hp, ih']

/-- Canonical-map witness for the `heap_lookup_by_f_isSomeData_lemma` parameter
binder `f`. -/
theorem holFmapAsFiniteSupportParamWitness_heapLookup_by_f_isSomeData_lemma_f
    (f : HolFiniteMapExact Nat Nat) (key : Nat) :
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (GcMapBroad.ofBroad (GcMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    GcMapBroad.ofBroad (GcMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- HOL `heap_lookup_by_f_isSomeData_lemma` ([local]): renaming a data element's
pointers by the partial collector's forwarding map matches the translated lookup
in the major collector's heap.

The HOL proof is about eighty lines of automation; the faithful rendering below
adds the address-recognition and forwarding-map lemmas above, which have no
HOL original. `FAPPLY f` is rendered with the canonical `holFapply`, covered by
the finite-map parameter qualifier for `f`. Length note: HOL is 77 lines;
Lean is 67 lines plus 211 lines of untagged helper proofs (12 declarations,
including heapLookup_toGenHeapList) = 278 lines (about 3.6x, disclosed over
2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml"
  "heap_lookup_by_f_isSomeData_lemma"
  (fmap_as_finite_support_parameters := [f])]
theorem heapLookup_by_f_isSomeData_lemma {α β γ : Type} (h1 : List (HeapElement α β))
    (x : Nat) (xs : List (HeapAddress α)) (state1 : GcState α β)
    (heap : List (HeapElement α β)) (conf : Config γ) (f : HolFiniteMapExact Nat Nat)
    (l : Nat) (d : β)
    (premise :
      heapLookup x (h1.map (toGenHeapElement conf) ++
        (heapExpand state1.n : List (HeapElement (DataSort (HeapAddress α) α) β))) =
      some (.dataElement (addrMap (holFapply f) (xs.map (toGenHeapAddress conf))) l d) ∧
      (∀ u ptr, .pointer ptr u ∈ xs →
        isSomeDataElement (heapLookup ptr heap)) ∧
      (∀ ptr u, .pointer ptr u ∈ xs.map (toGenHeapAddress conf) → f.lookup ptr ≠ none)) :
    heapLookup x (h1 ++ (heapExpand state1.n : List (HeapElement α β)) ++ state1.r1) =
      some (.dataElement
        (addrMap (holFapply (newForwardMap f conf heap)) xs) l d) := by
  obtain ⟨found, someData, inDom⟩ := premise
  change heapLookup x (toGenHeapList conf h1 ++
    (heapExpand state1.n : List (HeapElement (DataSort (HeapAddress α) α) β))) =
    some (.dataElement (addrMap (holFapply f) (toGenRoots conf xs)) l d) at found
  change (∀ ptr u, .pointer ptr u ∈ toGenRoots conf xs → f.lookup ptr ≠ none) at inDom
  have hx : x < heapLength (toGenHeapList conf h1 ++
      heapExpand (α := DataSort (HeapAddress α) α) (β := β) state1.n) :=
    heapLookup_less _ x _ found
  have hlen : heapLength (toGenHeapList conf h1 ++
      heapExpand (α := DataSort (HeapAddress α) α) (β := β) state1.n) =
      heapLength (h1 ++ heapExpand (α := α) (β := β) state1.n) := by
    rw [heapLength_append, heapLength_append, heapLength_toGenHeapList,
      heapLength_heapExpand_eq (α := DataSort (HeapAddress α) α) (β := β)
        (α' := α) (β' := β) state1.n]
  have hinside : x < heapLength (h1 ++ heapExpand (α := α) (β := β) state1.n) :=
    hlen ▸ hx
  have hprefix : heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n ++ state1.r1) =
      heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n) :=
    heapLookup_append_left _ x _ hinside
  have htrans : heapLookup x (toGenHeapList conf h1 ++
        heapExpand (α := DataSort (HeapAddress α) α) (β := β) state1.n) =
      (heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n)).map
        (toGenHeapElement conf) := by
    rw [← heapLookup_toGenHeapList conf
      (h1 ++ heapExpand (α := α) (β := β) state1.n) x]
    simp only [toGenHeapList, List.map_append, map_toGenHeapElement_heapExpand]
  have hfound : (heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n)).map
        (toGenHeapElement conf) =
      some (.dataElement (addrMap (holFapply f) (toGenRoots conf xs)) l d) := by
    rw [← htrans]
    exact found
  obtain ⟨el, hel⟩ : ∃ el, heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n) =
      some el := by
    cases hl : heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n) with
    | none =>
      rw [hl] at hfound
      simp at hfound
    | some el => exact ⟨el, rfl⟩
  have helmap : toGenHeapElement conf el =
      .dataElement (addrMap (holFapply f) (toGenRoots conf xs)) l d := by
    rw [hel] at hfound
    simpa using hfound
  cases el with
  | unused n =>
    simp [toGenHeapElement] at helmap
  | forwardPointer p a len =>
    simp [toGenHeapElement] at helmap
  | dataElement ptrs len payload =>
    simp only [toGenHeapElement] at helmap
    injection helmap with hptrs hlen' hpayload
    have haddr : addrMap (holFapply (newForwardMap f conf heap)) xs = ptrs :=
      addrMap_newForwardMap f conf heap xs ptrs hptrs someData inDom
    rw [hprefix, hel, haddr, hlen', hpayload]

/-- Flapjack proof infrastructure: replacing the two reference fields of a
state preserves the collector relation when the moved references are related
to the old remembered references. -/
private theorem simpleRel_setRefs {α β : Type} (conf : Config β) (s : GcState α β)
    (refs refs1 : List (HeapElement α β)) (r1Empty : s.r1 = []) (r2Eq : s.r2 = refs)
    (sim : List.Forall₂ (similarData conf) refs refs1) :
    simpleRel conf s { s with r1 := refs1, r2 := [] } := by
  classical
  have hlen := (similarData_lengths conf refs refs1 sim).2
  have hlenNil : heapLength ([] : List (HeapElement α β)) = 0 := rfl
  unfold simpleRel
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simpa using h
  · intro h
    simpa using h
  · rfl
  · rfl
  · intro bal
    rcases bal with ⟨hfwd, hseg⟩
    constructor
    · simpa using hfwd
    · cases seg : heapSegment (conf.genStart, conf.refsStart) s.heap with
      | none =>
          rw [seg] at hseg
          exact False.elim hseg
      | some parts =>
          obtain ⟨old, current, refsH⟩ := parts
          rw [seg] at hseg
          simp only [r1Empty, r2Eq, List.filter_nil, hlenNil, hlen] at hseg
          simp only [List.filter_nil, hlenNil]
          simpa only [Nat.zero_add, Nat.add_zero] using hseg
  · intro bad
    simpa [hasBadRef] using bad

open Classical in
/-- HOL `partial_gc_IMP` (`gen_gc_partialScript.sml:3204`): a successful partial
collection exposes the old segment, preserves the root count, bounds the copied
and reference heaps by the source heap, and relates every copied reference
element to the current generation. Length note: HOL is 99 lines; Lean is 226
lines plus 31 lines of untagged helper proofs (1 declaration, including
simpleRel_setRefs) = 257 lines (about 2.6x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gc_partialScript.sml" "partial_gc_IMP" 3204]
theorem partialGc_IMP_ok {α β : Type} (conf : Config β)
    (roots : List (HeapAddress α)) (heap : List (HeapElement α β))
    (roots1 : List (HeapAddress α)) (state1 : GcState α β)
    (premise : partialGc conf (roots, heap) = (roots1, state1) ∧ state1.ok = true) :
    state1.a = conf.genStart + heapLength state1.h1 ∧
      roots1.length = roots.length ∧
      heapLength state1.old = conf.genStart ∧
      heapLength (state1.old ++ state1.h1 ++ heapExpand state1.n) = conf.refsStart ∧
      (heap.filter isForwardPointer = [] →
        heapLength ((state1.old ++ state1.h1 ++ state1.r1).filter
            (fun e => decide (isDataElement e))) ≤
          heapLength (heap.filter (fun e => decide (isDataElement e)))) ∧
      List.Forall isDataElement state1.h1 ∧
      ∃ curr refs, heapSegment (conf.genStart, conf.refsStart) heap =
          some (state1.old, curr, refs) ∧
        List.Forall₂ (similarData conf) refs state1.r1 ∧
        ∀ xs l d, .dataElement xs l d ∈ state1.h1 ∧ conf.isRef d = true →
          ∃ xs' l' d', .dataElement xs' l' d' ∈ curr ∧ conf.isRef d' = true := by
  obtain ⟨run, ok⟩ := premise
  classical
  cases segment : heapSegment (conf.genStart, conf.refsStart) heap with
  | none =>
      simp [partialGc, segment] at run
      obtain ⟨_, rfl⟩ := run
      simp at ok
  | some parts =>
      obtain ⟨old, current, refs⟩ := parts
      simp only [partialGc, segment] at run
      let initial : GcState α β := { emptyGcState with
        heap := heap, old := old, r2 := refs, a := conf.genStart, n := heapLength current }
      change (let (roots', next) := gcMoveList conf initial roots
        let (refs1, afterRefs) := gcMoveRefList conf next refs
        (roots', gcMoveData conf { afterRefs with r1 := refs1, r2 := [] })) =
          (roots1, state1) at run
      cases rootRun : gcMoveList conf initial roots with
      | mk roots' st1 =>
        cases refRun : gcMoveRefList conf st1 refs with
        | mk refs1 st2 =>
          simp only [rootRun, refRun, Prod.mk.injEq] at run
          obtain ⟨hroots, hstate⟩ := run
          subst roots1
          subst state1
          set st3 : GcState α β := { st2 with r1 := refs1, r2 := [] } with hst3
          set s4 : GcState α β := gcMoveData conf st3 with hs4
          set df : HeapElement α β → Bool := fun e => decide (isDataElement e) with hdf
          have hdata : gcMoveData conf st3 = s4 := hs4.symm
          have ok4 : s4.ok = true := by
            rw [hs4, hst3]
            exact ok
          have ok3 : st3.ok = true := gcMoveData_ok' conf st3 s4 ⟨hdata, ok4⟩
          have ok2 : st2.ok = true := by
            have h := ok3
            rw [hst3] at h
            simpa using h
          have ok1 : st1.ok = true :=
            gcMoveRefList_ok' conf refs refs1 st1 st2 ⟨refRun, ok2⟩
          have rootImp := gcMoveList_IMP roots roots' initial st1 conf rootRun
          obtain ⟨rootLen, old1, _, _, _, r2_1, r1_1⟩ := rootImp
          have refImp := gcMoveRefList_IMP conf st1 refs st2 refs1 refRun
          obtain ⟨old2, r1_2, r2_2, _, _⟩ := refImp
          have dataImp := gcMoveData_IMP conf st3 s4 hdata
          obtain ⟨old3, r1_3, r2_3, _, _⟩ := dataImp
          have hst1R1 : st1.r1 = [] := by
            simpa [initial, emptyGcState] using r1_1
          have hst1R2 : st1.r2 = refs := by
            simpa [initial] using r2_1
          have hst2R1 : st2.r1 = [] := by
            rw [r1_2, hst1R1]
          have hst2R2 : st2.r2 = refs := by
            rw [r2_2, hst1R2]
          have hst2Old : st2.old = old := by
            rw [old2]
            simpa [initial] using old1
          have hst3R1 : st3.r1 = refs1 := by
            rw [hst3]
          have hst3R2 : st3.r2 = [] := by
            rw [hst3]
          have hst3Old : st3.old = st2.old := by
            rw [hst3]
          have s4R1 : s4.r1 = refs1 := by
            rw [r1_3, hst3R1]
          have s4R2 : s4.r2 = [] := by
            rw [r2_3, hst3R2]
          have s4Old : s4.old = old := by
            rw [old3, hst3Old, hst2Old]
          have h4h2 : s4.h2 = [] := by
            have h := gcMoveData_h2 conf st3 (by
              rw [hdata]
              exact ok4)
            simpa [hs4] using h
          obtain ⟨heapEq, oldLen, prefixLen, _⟩ :=
            heapSegment_imp heap conf.genStart conf.refsStart old current refs segment
          have hprefixSum : conf.genStart + heapLength current = conf.refsStart := by
            simpa [heapLength_append, oldLen] using prefixLen
          have hsimRefs : List.Forall₂ (similarData conf) refs refs1 :=
            gcMoveRefList_similar conf refs refs1 st1 st2 refRun
          have rel0 : simpleRel conf initial st1 :=
            gcMoveList_inv roots roots' initial st1 conf ⟨rootRun, ok1⟩
          have rel1 : simpleRel conf st1 st2 :=
            gcMoveRefList_inv refs refs1 st1 st2 conf ⟨refRun, ok2⟩
          have rel2 : simpleRel conf st2 st3 := by
            rw [hst3]
            exact simpleRel_setRefs conf st2 refs refs1 hst2R1 hst2R2 hsimRefs
          have relD : simpleRel conf st3 s4 :=
            gcMoveData_inv conf st3 s4 ⟨hdata, ok4⟩
          have rel01 : simpleRel conf initial st3 :=
            simpleRel_trans conf initial st1 st3
              ⟨rel0, simpleRel_trans conf st1 st2 st3 ⟨rel1, rel2⟩⟩
          have rel : simpleRel conf initial s4 :=
            simpleRel_trans conf initial st3 s4 ⟨rel01, relD⟩
          simp only [simpleRel] at rel
          rw [← hdf] at rel
          obtain ⟨_, relLen, relA, relH1, relDataLen, _, relBal, relBad⟩ := rel
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hA := relA (by simp [initial, emptyGcState, heapLength])
            simpa [h4h2, heapLength] using hA
          · exact rootLen.symm
          · simpa [s4Old] using oldLen
          · have hinitLen :
                heapLength (initial.h1 ++ initial.h2 ++ heapExpand initial.n) =
                  heapLength current := by
              simp [initial, emptyGcState, heapLength_heapExpand]
            have hrelLen := relLen.trans hinitLen
            have hbody : heapLength (s4.h1 ++ heapExpand s4.n) = heapLength current := by
              simpa [h4h2] using hrelLen
            rw [List.append_assoc, heapLength_append, s4Old, oldLen, hbody]
            exact hprefixSum
          · intro noFwd
            have hlenNil : heapLength ([] : List (HeapElement α β)) = 0 := rfl
            have balInit : balancedState conf initial := by
              unfold balancedState
              constructor
              · simp [initial, emptyGcState, noFwd, heapLength, List.map_nil,
                  List.sum_nil]
              · simp only [initial, emptyGcState, segment, List.filter_nil, heapLength,
                  List.map_nil, List.sum_nil, Nat.zero_add]
                omega
            have bal4 : balancedState conf s4 := relBal balInit
            unfold balancedState at bal4
            rw [← hdf] at bal4
            obtain ⟨balFwd, balSeg⟩ := bal4
            have h5 := relDataLen
            simp only [initial, h4h2, List.append_nil, heapLength_append] at h5
            have balFwdLen :
                heapLength (s4.heap.filter isForwardPointer) = heapLength s4.h1 := by
              simpa [h4h2, hlenNil] using balFwd
            have hDataEq := h5
            rw [← balFwdLen] at hDataEq
            have hforall : List.Forall isDataElement s4.h1 :=
              relH1 (by simp [initial, emptyGcState])
            have hfilterH1 : s4.h1.filter df = s4.h1 := by
              apply List.filter_eq_self.mpr
              intro e he
              exact decide_eq_true (List.forall_iff_forall_mem.mp hforall e he)
            have hfilterL : (s4.old ++ s4.h1 ++ s4.r1).filter df =
                s4.old.filter df ++ s4.h1 ++ s4.r1.filter df := by
              simp only [List.filter_append, hfilterH1]
            have hLhsLen : heapLength ((s4.old ++ s4.h1 ++ s4.r1).filter df) =
                heapLength (s4.old.filter df) + heapLength s4.h1 +
                  heapLength (s4.r1.filter df) := by
              rw [hfilterL, heapLength_append, heapLength_append]
            cases hseg4 : heapSegment (conf.genStart, conf.refsStart) s4.heap with
            | none =>
                rw [hseg4] at balSeg
                exact False.elim balSeg
            | some segParts =>
                obtain ⟨segOld, segCurr, segRefs⟩ := segParts
                rw [hseg4] at balSeg
                have hseg4Imp := heapSegment_imp s4.heap conf.genStart conf.refsStart
                  segOld segCurr segRefs hseg4
                have hseg4Len : heapLength (s4.heap.filter df) =
                    heapLength (segOld.filter df) + heapLength (segCurr.filter df) +
                      heapLength (segRefs.filter df) := by
                  rw [← hseg4Imp.1]
                  simp only [List.filter_append, heapLength_append]
                have hbalSeg := balSeg
                simp only [s4R2, List.filter_nil, hlenNil, Nat.add_zero] at hbalSeg
                have hsegLow :
                    heapLength (segOld.filter df) + heapLength (segRefs.filter df) ≤
                      heapLength (s4.heap.filter df) := by
                  rw [hseg4Len]
                  omega
                have h1fwd : heapLength s4.h1 =
                    heapLength (s4.heap.filter isForwardPointer) := balFwdLen.symm
                have hmain : heapLength (s4.old.filter df) + heapLength s4.h1 +
                    heapLength (s4.r1.filter df) ≤
                    heapLength (s4.heap.filter df) +
                      heapLength (s4.heap.filter isForwardPointer) := by
                  omega
                rw [hLhsLen]
                calc heapLength (s4.old.filter df) + heapLength s4.h1 +
                    heapLength (s4.r1.filter df) ≤
                    heapLength (s4.heap.filter df) +
                      heapLength (s4.heap.filter isForwardPointer) := hmain
                  _ = heapLength (heap.filter df) := hDataEq.symm
          · exact relH1 (by simp [initial, emptyGcState])
          · refine ⟨current, refs, ?_, ?_, ?_⟩
            · simp [s4Old]
            · rw [s4R1]
              exact hsimRefs
            · intro xs l d hmem
              obtain ⟨hmemH1, isRefD⟩ := hmem
              have bad4 : hasBadRef conf s4 := by
                unfold hasBadRef
                left
                exact ⟨xs, l, d, List.mem_append_left _ hmemH1, isRefD⟩
              have badInit : hasBadRef conf initial := relBad bad4
              unfold hasBadRef at badInit
              rcases badInit with hfirst | hsecond
              · obtain ⟨_, _, _, hmem0, _⟩ := hfirst
                simp [initial, emptyGcState] at hmem0
              · obtain ⟨xs0, l0, d0, ptr, low, high, lookup, isref0⟩ := hsecond
                simp only [initial] at lookup
                have hnotOld : ¬ ptr < heapLength old := by
                  rw [oldLen]
                  omega
                have hlookOld : heapLookup ptr heap =
                    heapLookup (ptr - heapLength old) (current ++ refs) := by
                  rw [← heapEq, List.append_assoc]
                  exact heapLookup_append_right old ptr (current ++ refs) hnotOld
                rw [hlookOld] at lookup
                have hinside : ptr - heapLength old < heapLength current := by
                  omega
                rw [heapLookup_append_left current (ptr - heapLength old) refs hinside]
                  at lookup
                exact ⟨xs0, l0, d0,
                  heapLookup_mem current (ptr - heapLength old)
                    (.dataElement xs0 l0 d0) lookup, isref0⟩

end Flapjack.Compiler.Backend.GenGcPartial
