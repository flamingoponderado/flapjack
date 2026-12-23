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
      exact simpleRel_trans conf s1 middle final head rest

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
          exact simpleRel_trans conf s1 middle final head rest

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
    have rel12 : simpleRel conf state next := simpleRel_trans conf state middle next rel1 rel2
    exact simpleRel_trans conf state next s2 rel12 rel3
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
theorem rootsOk_cons {α β γ : Type} (head : HeapAddress α) (tail : List (HeapAddress α))
    (heap : List (HeapElement β γ)) :
    rootsOk (head :: tail) heap → rootsOk tail heap := by
  intro h ptr value member
  exact h ptr value (List.mem_cons_of_mem _ member)

/-- HOL `heap_segment_length`, a local helper: splitting at the two heap-length
boundaries returns the three original heaps. -/
theorem heapSegment_length {α β : Type} (h1 h2 h3 : List (HeapElement α β)) :
    heapSegment (heapLength h1, heapLength h1 + heapLength h2) (h1 ++ h2 ++ h3) =
      some (h1, h2, h3) := by
  simp only [heapSegment]
  rw [List.append_assoc, heapSplit_length]
  simp [heapSplit_length]

/-- HOL `APPEND_LENGTH_IMP`, a local helper: concatenations of equal length
have equal halves. -/
theorem appendLengthImp {α : Type} (a b c d : List α)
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
theorem addrMap_id {α : Type} (f : Nat → Nat) (xs : List (HeapAddress α))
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
cannot return a data element. -/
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

theorem refsToRoots_append {α β γ : Type} (conf : Config β)
    (xs ys : List (HeapElement α γ)) :
    refsToRoots conf (xs ++ ys) = refsToRoots conf xs ++ refsToRoots conf ys := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | unused len => simp [refsToRoots, ih]
      | forwardPointer ptr value len => simp [refsToRoots, ih]
      | dataElement ptrs len payload =>
          simp only [refsToRoots, List.cons_append, List.append_assoc, ih]

theorem hasOldPtr_append {α β γ : Type} (conf : Config α)
    (xs ys : List (HeapElement β γ)) :
    ∀ ptr, hasOldPtr conf (xs ++ ys) ptr ↔ hasOldPtr conf xs ptr ∨ hasOldPtr conf ys ptr := by
  intro ptr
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

/-- HOL `MAP_to_gen_heap_address_11`: the address translation is injective. The HOL proof is a
one-line `Cases \\ Cases_on y \\ fs [to_gen_heap_address_def] \\ rw [] \\ fs []`; this explicit
case split of the two constructors and the three translation branches is the faithful rendering
of the same case analysis (about 60x the HOL length, noted per the explicit-case-split rule). -/
theorem toGenHeapAddress_11 {α β : Type} (conf : Config β) (x y : HeapAddress α)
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

/-- HOL `gc_move_list_APPEND` ([local]): moving a concatenated root list splits into the two
successive moves, with the results concatenated. -/
theorem gcMoveList_append {α β : Type} (conf : Config β) (state0 : GcState α β)
    (xs ys : List (HeapAddress α)) (roots' : List (HeapAddress α)) (state' : GcState α β)
    (h : gcMoveList conf state0 (xs ++ ys) = (roots', state')) :
    ∃ roots1 roots2 state1,
      gcMoveList conf state0 xs = (roots1, state1) ∧
      gcMoveList conf state1 ys = (roots2, state') ∧
      roots' = roots1 ++ roots2 := by
  induction xs generalizing state0 roots' state' with
  | nil => exact ⟨[], roots', state0, rfl, h, by simp⟩
  | cons root roots ih =>
      rw [List.cons_append] at h
      simp only [gcMoveList] at h
      rcases h1 : gcMove conf state0 root with ⟨root1, state1⟩
      rw [h1] at h
      dsimp only at h
      rcases h2 : gcMoveList conf state1 (roots ++ ys) with ⟨roots2, state2⟩
      rw [h2] at h
      dsimp only at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hr, hs⟩
      rw [← hr, ← hs]
      obtain ⟨roots1, roots2', state1', h3, h4, h5⟩ := ih state1 roots2 state2 h2
      refine ⟨root1 :: roots1, roots2', state1', ?_, h4, ?_⟩
      · simp [gcMoveList, h1, h3]
      · rw [h5]
        rfl

/-- HOL `gc_forward_ptr_data_pres` ([local]): forwarding preserves data-element membership, up
to the element found at the forwarded offset. -/
theorem gcForwardPtr_data_pres {α β : Type} (xs : List (HeapAddress α)) (l : Nat) (dd : β)
    (x : List (HeapElement α β)) (a : Nat) (ptr : Nat) (d : α) (ok : Bool)
    (x' : List (HeapElement α β)) (ok' : Bool)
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
theorem filter_isForward_toGen {α β γ : Type} (conf : Config γ) (xs : List (HeapElement α β))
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
theorem isSomeData_toGenHeap_imp {α β γ : Type} (xs : List (HeapElement α β)) (ptr : Nat)
    (conf : Config γ) (ys : List (HeapAddress (DataSort (HeapAddress α) α))) (l : Nat) (d : β)
    (h : heapLookup ptr (toGenHeapList conf xs) = some (.dataElement ys l d)) :
    isSomeDataElement (heapLookup ptr xs) := by
  have h' : isSomeDataElement (heapLookup ptr (toGenHeapList conf xs)) := ⟨ys, l, d, h⟩
  simpa [toGenHeapList] using (isSomeDataElement_toGenHeapElement conf xs ptr).mp h'

/-- HOL `to_gen_heap_element_isSomeData` ([local]): the translated heap list finds a data
element only where the source heap does. -/
theorem toGenHeapElement_isSomeData {α β γ : Type} (conf : Config γ)
    (xs : List (HeapElement α β)) (n : Nat)
    (h : isSomeDataElement (heapLookup n (toGenHeapList conf xs))) :
    isSomeDataElement (heapLookup n xs) := by
  simpa [toGenHeapList] using (isSomeDataElement_toGenHeapElement conf xs n).mp h

/-- HOL `MEM_heap_old` ([local]): a lookup below the current-generation start finds an
element of the old-generation segment. -/
theorem mem_heapOld {α β : Type} (heap : List (HeapElement α β))
    (heapOld heapCurrent heapRefs : List (HeapElement α β)) (n m i : Nat)
    (x : HeapElement α β)
    (segment : heapSegment (n, m) heap = some (heapOld, heapCurrent, heapRefs))
    (_ordered : n ≤ m) (below : i < n) (found : heapLookup i heap = some x) :
    x ∈ heapOld := by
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
theorem heapLookup_old_alt {α β : Type} (conf : Config β) (roots : List (HeapAddress α))
    (heap : List (HeapElement α β)) (roots1 : List (HeapAddress α)) (state1 : GcState α β)
    (x : Nat) (ys : List (HeapElement α β))
    (run : partialGc conf (roots, heap) = (roots1, state1)) (invariant : genInv conf heap)
    (someData : isSomeDataElement (heapLookup x heap)) (before : x < conf.genStart) :
    isSomeDataElement (heapLookup x (state1.old ++ ys)) := by
  obtain ⟨children, len, data, found⟩ := someData
  exact ⟨children, len, data,
    heapLookup_old conf roots roots1 heap state1 x ys children len data run invariant found before⟩

/-- HOL `heap_lookup_refs_IMP_ALT` ([local]): a reference-region object is still found after
collection, with its size and payload preserved. -/
theorem heapLookup_refs_alt {α β : Type} (conf : Config β) (roots : List (HeapAddress α))
    (heap : List (HeapElement α β)) (roots1 : List (HeapAddress α)) (state1 : GcState α β)
    (x : Nat)
    (run : partialGc conf (roots, heap) = (roots1, state1)) (invariant : genInv conf heap)
    (someData : isSomeDataElement (heapLookup x heap))
    (prefixSize : heapLength (state1.old ++ state1.h1 ++ heapExpand state1.n) = conf.refsStart)
    (after : conf.refsStart ≤ x) :
    isSomeDataElement
      (heapLookup x (state1.old ++ state1.h1 ++ heapExpand state1.n ++ state1.r1)) := by
  obtain ⟨children, len, data, found⟩ := someData
  obtain ⟨children1, refFound⟩ :=
    heapLookup_refs conf roots roots1 heap state1 x children len data run invariant found prefixSize
      after
  exact ⟨children1, len, data, refFound⟩

/-- HOL `new_f_FDOM` ([local]): the domain of the partial collector's forwarding map. HOL's
`FDOM` membership is rendered as `lookup x ≠ none`, and `x IN IMAGE ($+ gen_start) (FDOM f)`
as `f.lookup (x - gen_start) ≠ none` (the `else` branch implies `gen_start ≤ x`). -/
theorem newForwardMap_fdom {α β γ : Type} (f : HolFiniteMapExact Nat Nat) (conf : Config γ)
    (heap : List (HeapElement α β)) (x : Nat)
    (valid : ∀ i, f.lookup i ≠ none → isSomeDataElement (heapLookup (i + conf.genStart) heap)) :
    ((newForwardMap f conf heap).lookup x ≠ none) ↔
      (if x < conf.genStart ∨ conf.refsStart ≤ x then isSomeDataElement (heapLookup x heap)
        else f.lookup (x - conf.genStart) ≠ none) := by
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
        cases hf : f.lookup (x - conf.genStart) with
        | none => simp
        | some value => simp
    · rw [ite_eq_right hge]
      rw [ite_eq_left (Or.inl (by omega))]
      have hnot : ¬ isSomeDataElement (heapLookup x heap) := by
        intro hs
        exact hold (holdSplit.mpr ⟨hs, Or.inl (by omega)⟩)
      exact ⟨fun h => absurd h (by simp), fun h => absurd h hnot⟩

/-- HOL `new_f_FAPPLY` ([local]): applying the forwarding map. The HOL value
`f ' (x - gen_start)` is rendered as `(f.lookup (x - gen_start)).getD 0`; the domain
hypothesis guarantees the key is present, so the default is never used. -/
theorem newForwardMap_fapply {α β γ : Type} (f : HolFiniteMapExact Nat Nat) (conf : Config γ)
    (heap : List (HeapElement α β)) (x : Nat)
    (defined : (newForwardMap f conf heap).lookup x ≠ none)
    (valid : ∀ i, f.lookup i ≠ none → isSomeDataElement (heapLookup (i + conf.genStart) heap)) :
    (newForwardMap f conf heap).lookup x =
      some (if x < conf.genStart ∨ conf.refsStart ≤ x then x
        else conf.genStart + (f.lookup (x - conf.genStart)).getD 0) := by
  have holdSplit : (x ∈ fOldPtrs conf heap) ↔
      (isSomeDataElement (heapLookup x heap) ∧ (x < conf.genStart ∨ conf.refsStart ≤ x)) := by
    simp [fOldPtrs]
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
        | some value => simp
    · have hlow : x < conf.genStart := by omega
      rw [ite_eq_left (Or.inl hlow)]
      exfalso
      apply defined
      change newForwardLookup f.lookup conf heap x = none
      unfold newForwardLookup
      rw [ite_eq_right hold, ite_eq_right hge]

/-- HOL `MEM_to_gen_heap_IMP_MEM` ([local]): a pointer occurring in a translated data
element comes from a pointer inside the generation, with the translated address and value. -/
theorem mem_toGenHeap_imp_mem {α β γ : Type} (conf : Config γ)
    (heapCurrent : List (HeapElement α β))
    (xs : List (HeapAddress (DataSort (HeapAddress α) α))) (l : Nat) (d : β) (ptr : Nat)
    (u : DataSort (HeapAddress α) α)
    (member : .dataElement xs l d ∈ toGenHeapList conf heapCurrent)
    (ptrMember : .pointer ptr u ∈ xs) :
    ∃ xs' u' ptr', .dataElement xs' l d ∈ heapCurrent ∧ .pointer ptr' u' ∈ xs' ∧
      xs = xs'.map (toGenHeapAddress conf) ∧ ptr = ptr' - conf.genStart ∧ u = .real u' ∧
      ptr' < conf.refsStart ∧ conf.genStart ≤ ptr' := by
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
segments and reference lists, the heap length, and data-element lookups. -/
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
data-element lookup of the reference segment. -/
theorem partialGc_IMP {α β : Type} (conf : Config β) (roots roots1 : List (HeapAddress α))
    (heap heapOld heapCurrent heapRefs : List (HeapElement α β)) (state1 : GcState α β)
    (run : partialGc conf (roots, heap) = (roots1, state1))
    (segment : heapSegment (conf.genStart, conf.refsStart) heap =
      some (heapOld, heapCurrent, heapRefs)) :
    state1.old = heapOld ∧ heapLength state1.r1 = heapLength heapRefs ∧
      roots.length = roots1.length ∧
      (∀ ptr, isSomeDataElement (heapLookup ptr heapRefs) →
        isSomeDataElement (heapLookup ptr state1.r1)) := by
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
theorem length_addrMap {α : Type} (f : Nat → Nat) (xs : List (HeapAddress α)) :
    (addrMap f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      cases head
      all_goals simp [addrMap, ih]

/-- HOL `ptr_Real_lemma` ([local]): an in-generation pointer is translated to the shifted
address and the real value. -/
theorem ptr_real_lemma {α β : Type} (conf : Config β) (ptr : Nat) (u : α)
    (ys : List (HeapAddress α)) (member : .pointer ptr u ∈ ys) (low : conf.genStart ≤ ptr)
    (high : ptr < conf.refsStart) :
    .pointer (ptr - conf.genStart) (.real u) ∈ ys.map (toGenHeapAddress conf) := by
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
theorem gcMoveRefList_isSomeDataElement {α β γ : Type} (conf : Config γ)
    (refs : List (HeapElement α β)) (ptr : Nat) (state : GcState α γ) (state1 : GcState α γ)
    (refs1 : List (HeapElement α β)) (run : gcMoveRefList conf state refs = (refs1, state1))
    (someData : isSomeDataElement (heapLookup ptr refs)) :
    isSomeDataElement (heapLookup ptr refs1) :=
  (gcMoveRefList_IMP conf state refs state1 refs1 run).2.2.2.2 ptr someData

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
translated heap prefix is found in the source prefix. -/
theorem isSomeData_toGenHeap_imp_isSomeData {α β γ : Type} (conf : Config γ)
    (heap : List (HeapElement α β)) (state1 : GcState α γ) (ptr : Nat)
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
theorem partialGc_refs_isSomeDataElement {α β : Type} (conf : Config β)
    (roots roots1 : List (HeapAddress α)) (ptr : Nat) (heap : List (HeapElement α β))
    (state1 : GcState α β) (heapCurrent heapRefs : List (HeapElement α β))
    (run : partialGc conf (roots, heap) = (roots1, state1))
    (segment : heapSegment (conf.genStart, conf.refsStart) heap =
      some (state1.old, heapCurrent, heapRefs))
    (someData : isSomeDataElement (heapLookup ptr heapRefs)) :
    isSomeDataElement (heapLookup ptr state1.r1) :=
  (partialGc_IMP conf roots roots1 heap state1.old heapCurrent heapRefs state1 run segment).2.2.2
    ptr someData

/-- HOL `new_f_old_parts` ([local]): outside the collected generation the forwarding map
returns the address unchanged. -/
theorem newForwardMap_oldParts {α β γ : Type} (f : HolFiniteMapExact Nat Nat) (conf : Config γ)
    (heap : List (HeapElement α β)) (n : Nat)
    (defined : (newForwardMap f conf heap).lookup n ≠ none)
    (valid : ∀ i, f.lookup i ≠ none → isSomeDataElement (heapLookup (i + conf.genStart) heap))
    (outside : n < conf.genStart ∨ conf.refsStart ≤ n) :
    (newForwardMap f conf heap).lookup n = some n := by
  rw [newForwardMap_fapply f conf heap n defined valid, ite_eq_left outside]

/-- HOL `gc_move_with_refs` ([local]): moving a root commutes with replacing the reference
list. -/
theorem gcMove_with_refs {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) (l : HeapAddress α) :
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
theorem gcMoveList_with_refs {α β : Type} (conf : Config β) (state : GcState α β)
    (refs : List (HeapElement α β)) (l : List (HeapAddress α)) :
    gcMoveList conf { state with r1 := refs } l =
      (let (xs, s) := gcMoveList conf state l
       (xs, { s with r1 := refs })) := by
  induction l generalizing state with
  | nil => rfl
  | cons root roots ih =>
      simp only [gcMoveList]
      rw [gcMove_with_refs]
      rw [ih]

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
theorem mem_refsToRoots_of_dataElement {α β : Type} (conf : Config β)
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
theorem refs_root_imp_isSomeData {α β : Type} (conf : Config β) (state1 : GcState α β)
    (refs : List (HeapElement α β)) (xs : List (HeapAddress α)) (l : Nat) (d : β)
    (ptr : Nat) (u : α)
    (dataMem : .dataElement xs l d ∈ refs) (ptrMem : .pointer ptr u ∈ xs)
    (rootsOkH : rootsOk (refsToRoots conf refs)
      (toGenHeapList conf state1.h1 ++ heapExpand state1.n))
    (high : ptr < conf.refsStart) (low : ¬ ptr < conf.genStart) :
    isSomeDataElement (heapLookup (ptr - conf.genStart) (state1.h1 ++ heapExpand state1.n)) := by
  have htrans : .pointer (ptr - conf.genStart) (.real u) ∈ xs.map (toGenHeapAddress conf) :=
    ptr_real_lemma conf ptr u xs ptrMem (by omega) high
  have hmember : .pointer (ptr - conf.genStart) (.real u) ∈ refsToRoots conf refs :=
    mem_refsToRoots_of_dataElement conf refs xs l d dataMem _ htrans
  obtain ⟨ys, len', payload', hlookup⟩ := rootsOkH _ _ hmember
  exact isSomeData_toGenHeap_imp_isSomeData conf state1.h1 state1 (ptr - conf.genStart)
    ⟨ys, len', payload', hlookup⟩

/-- HOL `IMP_gen_inv` ([local]): heap validity together with the generation constraints
implies the collector invariant. -/
theorem imp_genInv {α β : Type} (heap : List (HeapElement α β)) (conf : Config β)
    (ok : heapOk heap conf.limit) (genOk : heapGenOk heap conf) :
    genInv conf heap := by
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
the reference list. -/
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
        have hlist := gcMoveList_with_refs conf state refs roots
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
      addrMap (fun a => (f.lookup a).getD 0) (toGenRoots conf xs))
    (someData : ∀ u ptr, .pointer ptr u ∈ xs → isSomeDataElement (heapLookup ptr heap))
    (inDom : ∀ ptr u, .pointer ptr u ∈ toGenRoots conf xs → f.lookup ptr ≠ none) :
    addrMap (fun a => ((newForwardMap f conf heap).lookup a).getD 0) xs = ptrs := by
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
          addrMap (fun a => (f.lookup a).getD 0) (toGenRoots conf (head :: tail)) := by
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
          have hp : ((newForwardMap f conf heap).lookup p).getD 0 = p := by
            rw [newForwardMap_atOldPtr f conf heap p hold]
            rfl
          have ih' := ih qs hrest someDataTail inDomTail
          simp [addrMap, hq', hp, ih']
        · have low : conf.genStart ≤ p := Nat.le_of_not_lt (fun hlt => out (Or.inl hlt))
          have high : p < conf.refsStart := Nat.lt_of_not_le (fun hle => out (Or.inr hle))
          have hmember : .pointer (p - conf.genStart) (.real v) ∈
              toGenRoots conf (.pointer p v :: tail) := by
            simpa [toGenRoots] using
              ptr_real_lemma conf p v (.pointer p v :: tail) (by simp) low high
          have hsome : f.lookup (p - conf.genStart) ≠ none := inDom _ _ hmember
          simp only [toGenRoots, List.map_cons] at htrans
          rw [toGenHeapAddress_gen conf p v low high] at htrans
          simp only [addrMap] at htrans
          injection htrans with hq hrest
          obtain ⟨a, hq', alow, _ahigh, adiff⟩ :=
            toGenHeapAddress_pointer_inv conf q _ v hq
          have hp : ((newForwardMap f conf heap).lookup p).getD 0 = a := by
            rw [newForwardMap_atGenPtr_getD f conf heap p low high hsome, ← adiff]
            exact Nat.add_sub_cancel' alow
          have ih' := ih qs hrest someDataTail inDomTail
          simp [addrMap, hq', hp, ih']

/-- HOL `heap_lookup_by_f_isSomeData_lemma` ([local]): renaming a data element's
pointers by the partial collector's forwarding map matches the translated lookup
in the major collector's heap.

The HOL proof is about fifty lines of automation; the faithful rendering below
adds the address-recognition and forwarding-map lemmas above, which have no
HOL original.

Two `heapExpand` occurrences are instantiated at different element types: the
HOL statement uses one term for both, while the Lean translation of the heap
element changes the address type (`toGenHeapElement`). -/
theorem heapLookup_by_f_isSomeData_lemma {α β γ : Type} (h1 : List (HeapElement α β))
    (x : Nat) (xs : List (HeapAddress α)) (state1 : GcState α β)
    (heap : List (HeapElement α β)) (conf : Config γ) (f : HolFiniteMapExact Nat Nat)
    (l : Nat) (d : β)
    (found : heapLookup x (toGenHeapList conf h1 ++
        heapExpand (α := DataSort (HeapAddress α) α) (β := β) state1.n) =
      some (.dataElement (addrMap (fun a => (f.lookup a).getD 0) (toGenRoots conf xs)) l d))
    (someData : ∀ u ptr, .pointer ptr u ∈ xs → isSomeDataElement (heapLookup ptr heap))
    (inDom : ∀ ptr u, .pointer ptr u ∈ toGenRoots conf xs → f.lookup ptr ≠ none) :
    heapLookup x (h1 ++ heapExpand (α := α) (β := β) state1.n ++ state1.r1) =
      some (.dataElement
        (addrMap (fun a => ((newForwardMap f conf heap).lookup a).getD 0) xs) l d) := by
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
      some (.dataElement (addrMap (fun a => (f.lookup a).getD 0) (toGenRoots conf xs)) l d) := by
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
      .dataElement (addrMap (fun a => (f.lookup a).getD 0) (toGenRoots conf xs)) l d := by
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
    have haddr : addrMap (fun a => ((newForwardMap f conf heap).lookup a).getD 0) xs = ptrs :=
      addrMap_newForwardMap f conf heap xs ptrs hptrs someData inDom
    rw [hprefix, hel, haddr, hlen', hpayload]

end Flapjack.Compiler.Backend.GenGcPartial
