module

public import Flapjack.Compiler.Backend.GenGc.Proofs.Invariant
public import Flapjack.Compiler.Backend.DataToWord.Proofs.Memory.CollectorSimple

@[expose] public section

/-! Abstract heap correctness for major collection. -/
namespace Flapjack.Compiler.Backend.GenGc
open Flapjack Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.DataToWord.Proofs.Memory

/-- A major collection of well-formed input produces well-formed roots and
heap, with all objects reachable and free space at the recorded boundary.
This Flapjack consequence connects the collector invariant with the abstract
memory infrastructure; it is not yet a reviewed HOL theorem port. -/
theorem genGc_abstract_structure {α β : Type} (conf : Config β)
    (roots : List (HeapAddress α)) (heap : List (HeapElement α β))
    (rootOk : rootsOk roots heap) (heapGood : heapOk heap conf.limit) :
    ∃ (roots1 : List (HeapAddress α)) (state : GcState α β),
      genGc conf (roots, heap) = (roots1, state) ∧
      state.ok = true ∧ state.a = heapLength state.h1 ∧
      rootsOk roots1 (state.h1 ++ heapExpand state.n ++ state.r1) ∧
      heapOk (state.h1 ++ heapExpand state.n ++ state.r1) conf.limit ∧
      unusedSpaceInv state.a state.n (state.h1 ++ heapExpand state.n ++ state.r1) ∧
      allReachableFromRoots roots1 (state.h1 ++ heapExpand state.n ++ state.r1) ∧
      heapLength (heapFilter (reachableAddresses roots heap) heap) = heapLength (state.h1 ++ state.r1) := by
  obtain ⟨state, run, rootDomain, invariant, h2, r4, r3, r2⟩ :=
    genGc_invariant conf roots heap rootOk heapGood
  let f := heapMap 0 state.heap
  have domain := gcInv_final_domain conf state heap roots invariant h2 r4 r3 r2 rootDomain
  have range := gcInv_final_range conf state heap roots invariant h2 r4 r3 r2
  have related := gcInv_final_related conf state heap roots invariant h2 r4 r3 r2
  have filtered := gcInv_final_filterLength conf state heap roots invariant h2 r4 r3 r2
  have allocated : state.a = heapLength state.h1 := by simpa [h2] using invariant.1.symm
  have size : heapLength (state.h1 ++ heapExpand state.n ++ state.r1) = conf.limit := by
    have balance := invariant.2.1
    simpa [heapLength_append, heapLength_heapExpand, h2, r4, r3, r2, allocated, Nat.add_assoc] using balance
  have h1Data : ∀ element ∈ state.h1, isDataElement element := invariant.2.2.2.2.2.2.2.1
  have r1Data : ∀ element ∈ state.r1, isDataElement element := invariant.2.2.2.2.2.2.2.2.2.1
  have h1NoForward : state.h1.filter isForwardPointer = [] := by
    have result := filter_forward_heapExpand state.h1 0 h1Data
    simpa [heapExpand] using result
  have r1NoForward : state.r1.filter isForwardPointer = [] := by
    have result := filter_forward_heapExpand state.r1 0 r1Data
    simpa [heapExpand] using result
  have expansionNoForward : (heapExpand state.n : List (HeapElement α β)).filter isForwardPointer = [] := by
    cases state.n <;> simp [heapExpand, isForwardPointer]
  have noForward : (state.h1 ++ heapExpand state.n ++ state.r1).filter isForwardPointer = [] := by
    simp [List.filter_append, h1NoForward, r1NoForward, expansionNoForward]
  have free : unusedSpaceInv state.a state.n (state.h1 ++ heapExpand state.n ++ state.r1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro nonzero
      cases eq : state.n with
      | zero => exact False.elim (nonzero eq)
      | succ n =>
        rw [allocated]
        simpa [eq, heapExpand, List.append_assoc] using
          (heapLookup_prefix state.h1 state.r1 (.unused n))
    · simp [heapLength_append, heapLength_heapExpand, allocated]
    · refine ⟨state.h1, heapExpand state.n ++ state.r1, ?_, h1Data⟩
      simpa [allocated, List.append_assoc] using DataToWord.Proofs.Gc.heapSplit_append state.h1 (heapExpand state.n ++ state.r1)
  refine ⟨addrMap (holFapply f) roots, state, run, invariant.2.2.2.2.1, allocated, ?_, ?_, free, ?_, ?_⟩
  · exact rootsOk_gcRelated roots heap _ f related rootDomain
  · exact heapOk_gcRelated heap _ f conf.limit related range size noForward
  · exact imp_allReachableFromRoots f roots heap _ domain range related
  · rw [← domain]
    exact filtered.symm

/-- Major collection preserves the combined data stack and reference
invariant. The source's separate thunk-inlining stage is not included here. -/
theorem genGc_stack_reference {width : Nat} [NeZero width]
    (wordConf : DataToWord.Config) (next : Nat) (stack : List DataSem.Value)
    (refs : Spt (BvlSem.Ref DataSem.Value))
    (roots : List (HeapAddress (WordLocW width))) (heap : ValueHeap width)
    (conf : Config (HeapTag × List (WordLocW width))) (bigEndian : Bool)
    (rootOk : rootsOk roots heap) (heapGood : heapOk heap conf.limit)
    (valid : bcStackRefInv wordConf next stack refs (roots, heap, bigEndian)) :
    ∃ roots1 state,
      genGc conf (roots, heap) = (roots1, state) ∧
      bcStackRefInv wordConf next stack refs
        (roots1, state.h1 ++ heapExpand state.n ++ state.r1, bigEndian) := by
  obtain ⟨state, run, rootDomain, invariant, h2, r4, r3, r2⟩ :=
    genGc_invariant conf roots heap rootOk heapGood
  let f := heapMap 0 state.heap
  have related := gcInv_final_related conf state heap roots invariant h2 r4 r3 r2
  exact ⟨addrMap (holFapply f) roots, state, run,
    bcStackRefInv_gcRelated wordConf next stack refs roots heap _ bigEndian f related rootDomain valid⟩

/-- The same major-collection result satisfies both the abstract heap
conditions and the stack/reference invariant. -/
theorem genGc_abstract_memory {width : Nat} [NeZero width]
    (wordConf : DataToWord.Config) (next : Nat) (stack : List DataSem.Value)
    (refs : Spt (BvlSem.Ref DataSem.Value))
    (roots : List (HeapAddress (WordLocW width))) (heap : ValueHeap width)
    (conf : Config (HeapTag × List (WordLocW width))) (bigEndian : Bool)
    (rootOk : rootsOk roots heap) (heapGood : heapOk heap conf.limit)
    (valid : bcStackRefInv wordConf next stack refs (roots, heap, bigEndian)) :
    ∃ roots1 state,
      genGc conf (roots, heap) = (roots1, state) ∧
      state.ok = true ∧ state.a = heapLength state.h1 ∧
      rootsOk roots1 (state.h1 ++ heapExpand state.n ++ state.r1) ∧
      heapOk (state.h1 ++ heapExpand state.n ++ state.r1) conf.limit ∧
      unusedSpaceInv state.a state.n (state.h1 ++ heapExpand state.n ++ state.r1) ∧
      allReachableFromRoots roots1 (state.h1 ++ heapExpand state.n ++ state.r1) ∧
      heapLength (heapFilter (reachableAddresses roots heap) heap) = heapLength (state.h1 ++ state.r1) ∧
      bcStackRefInv wordConf next stack refs
        (roots1, state.h1 ++ heapExpand state.n ++ state.r1, bigEndian) := by
  obtain ⟨roots1, state, run, ok, allocated, rootsGood, heapWell, free, reachable, filtered⟩ :=
    genGc_abstract_structure conf roots heap rootOk heapGood
  obtain ⟨roots2, state2, run2, stackValid⟩ :=
    genGc_stack_reference wordConf next stack refs roots heap conf bigEndian rootOk heapGood valid
  have equal : (roots1, state) = (roots2, state2) := run.symm.trans run2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
  exact ⟨roots1, state, run, ok, allocated, rootsGood, heapWell, free, reachable, filtered, stackValid⟩

/-- Major collection establishes the generational heap partition and the
new generation starts at the allocation boundary. -/
theorem genGc_kindInv {α β : Type} (wordConf : DataToWord.Config)
    (conf : Config (HeapTag × β)) (sizes : List Nat) (roots : List (HeapAddress α))
    (heap : List (HeapElement α (HeapTag × β)))
    (kind : wordConf.gcKind = .generational sizes)
    (classify : ∀ tag payload, conf.isRef (tag, payload) = true ↔ isMutTag tag)
    (rootOk : rootsOk roots heap) (heapGood : heapOk heap conf.limit) :
    ∃ roots1 state,
      genGc conf (roots, heap) = (roots1, state) ∧
      gcKindInv wordConf state.a state.n 0 (.genState 0 (sizes.map fun _ => state.a))
        (state.h1 ++ heapExpand state.n ++ state.r1) := by
  obtain ⟨state, run, _, invariant, h2, r4, r3, r2⟩ :=
    genGc_invariant conf roots heap rootOk heapGood
  obtain ⟨roots1, state1, run1, _, _, _, targetGood, _, _, _⟩ :=
    genGc_abstract_structure conf roots heap rootOk heapGood
  have equal : (addrMap (heapMap1 state.heap) roots, state) = (roots1, state1) := run.symm.trans run1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
  have allocated : state.a = heapLength state.h1 := by simpa [h2] using invariant.1.symm
  have partition := genGc_dataRefsSplit conf roots heap classify
  rw [run] at partition
  have h1NonRef : ∀ e ∈ state.h1, ¬ isRef e := fun e member => (partition.1 e member).2
  have r1Ref : ∀ e ∈ state.r1, isRef e := partition.2.2.1
  have noGap : ∀ ptr, isSomeDataElement (heapLookup ptr (state.h1 ++ heapExpand state.n ++ state.r1)) →
      ptr < state.a ∨ state.a + state.n ≤ ptr := by
    intro ptr found
    have member := (gcInv_final_target conf state heap roots invariant h2 r4 r3 r2 ptr).mpr found
    rcases member with data | refs
    · left
      have bound := heapAddresses_less_heapLength state.h1 0 ptr data
      omega
    · right
      exact heapAddresses_base_le state.r1 (state.a + state.n) ptr refs
  have startOk : genStartOk (state.h1 ++ heapExpand state.n ++ state.r1) (state.a + state.n) state.a := by
    refine ⟨state.h1, heapExpand state.n ++ state.r1, ?_, ?_⟩
    · simpa [allocated, List.append_assoc] using
        DataToWord.Proofs.Gc.heapSplit_append state.h1 (heapExpand state.n ++ state.r1)
    · intro xs len payload ptr value pair
      have member : .dataElement xs len payload ∈ state.h1 ++ heapExpand state.n ++ state.r1 := by
        simp [pair.1]
      exact noGap ptr (targetGood.2.2 xs len payload ptr value ⟨member, pair.2⟩)
  have prefixNonRef : ∀ e ∈ state.h1 ++ heapExpand state.n, ¬ isRef e := by
    intro e member
    simp only [List.mem_append] at member
    rcases member with data | unused
    · exact h1NonRef e data
    · cases nEq : state.n with
      | zero => simp [heapExpand, nEq] at unused
      | succ n =>
        simp [heapExpand, nEq] at unused
        subst e
        simp [isRef]
  refine ⟨addrMap (heapMap1 state.heap) roots, state, run, ?_⟩
  simp only [gcKindInv, kind, Nat.add_zero, genStateOk]
  refine ⟨⟨?_, ?_⟩, state.h1 ++ heapExpand state.n, state.r1, ?_, prefixNonRef, r1Ref⟩
  · intro start member
    simp only [List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact Nat.le_refl _
  · intro start member
    simp only [List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact startOk
  · have split := DataToWord.Proofs.Gc.heapSplit_append (state.h1 ++ heapExpand state.n) state.r1
    rw [heapLength_append, heapLength_heapExpand, ← allocated] at split
    simpa [List.append_assoc] using split

/-- Original `gc_move_thm`: moving one root from a valid invariant state
yields the renamed root, extends the forwarding map, preserves lookup
observability and the invariant. The map observations are the canonical
`heapMap` finite-map translation.
Length note: HOL is 405 lines; Lean is 19 lines plus 734 lines of untagged
helper proofs (21 declarations, including gcInv_move) = 753 lines (about
1.9x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_thm"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem gcMove_thm {α β : Type} (x : HeapAddress α) (state : GcState α β)
    (conf : Config β) (heap0 : List (HeapElement α β)) (roots0 : List (HeapAddress α))
    (premise : gcInv conf state heap0 roots0 ∧
      (∀ (ptr : Nat) (u : α), x = .pointer ptr u →
        isSomeDataOrForward (heapLookup ptr state.heap) ∧
          reachableAddresses roots0 heap0 ptr)) :
    ∃ state' : GcState α β,
      gcMove conf state x = (addrApply (heapMap1 state'.heap) x, state') ∧
      (∀ (ptr : Nat) (u : α), x = .pointer ptr u →
        (heapMap 0 state'.heap).lookup ptr ≠ none) ∧
      (∀ ptr : Nat, isSomeDataOrForward (heapLookup ptr state.heap) ↔
        isSomeDataOrForward (heapLookup ptr state'.heap)) ∧
      (∀ (i j : Nat), (heapMap 0 state.heap).lookup i = some j →
        (heapMap 0 state'.heap).lookup i = some j) ∧
      gcInv conf state' heap0 roots0 := by
  obtain ⟨invariant, valid⟩ := premise
  obtain ⟨next, run, domain, observation, submap, nextInv⟩ :=
    gcInv_move conf state heap0 roots0 x invariant valid
  exact ⟨next, run, domain, observation, submap, nextInv⟩

/-- Original `gc_move_list_thm`: moving a list of valid roots renames them
through the final forwarding map and preserves invariant and map extension.
Length note: HOL is 40 lines; Lean is 17 lines plus 785 lines of untagged
helper proofs (22 declarations, including gcInv_moveList) = 802 lines (about
20.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_list_thm"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem gcMoveList_thm {α β : Type} (xs : List (HeapAddress α)) (state : GcState α β)
    (conf : Config β) (heap0 : List (HeapElement α β)) (roots0 : List (HeapAddress α))
    (premise : gcInv conf state heap0 roots0 ∧
      (∀ (ptr : Nat) (u : α), .pointer ptr u ∈ xs →
        isSomeDataOrForward (heapLookup ptr state.heap) ∧
          reachableAddresses roots0 heap0 ptr)) :
    ∃ state' : GcState α β,
      gcMoveList conf state xs = (addrMap (heapMap1 state'.heap) xs, state') ∧
      (∀ (ptr : Nat) (u : α), .pointer ptr u ∈ xs →
        (heapMap 0 state'.heap).lookup ptr ≠ none) ∧
      (∀ ptr : Nat, isSomeDataOrForward (heapLookup ptr state.heap) ↔
        isSomeDataOrForward (heapLookup ptr state'.heap)) ∧
      (∀ (i j : Nat), (heapMap 0 state.heap).lookup i = some j →
        (heapMap 0 state'.heap).lookup i = some j) ∧
      gcInv conf state' heap0 roots0 := by
  obtain ⟨invariant, valid⟩ := premise
  exact gcInv_moveList conf state heap0 roots0 xs invariant valid

/-- Original `gc_move_data_thm`: scanning pending copied data preserves the
invariant, extends the forwarding map and empties h2, r3 and r2.
Length note: HOL is 132 lines; Lean is 13 lines plus 1062 lines of untagged
helper proofs (30 declarations, including gcInv_moveData) = 1075 lines (about
8.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_data_thm"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem gcMoveData_thm {α β : Type} (conf : Config α) (state : GcState β α)
    (heap0 : List (HeapElement β α)) (roots0 : List (HeapAddress β))
    (premise : gcInv conf state heap0 roots0 ∧ state.r3 = [] ∧ state.r2 = []) :
    ∃ state' : GcState β α,
      gcMoveData conf state = state' ∧
      (∀ (i j : Nat), (heapMap 0 state.heap).lookup i = some j →
        (heapMap 0 state'.heap).lookup i = some j) ∧
      gcInv conf state' heap0 roots0 ∧
      state'.h2 = [] ∧ state'.r3 = [] ∧ state'.r2 = [] := by
  obtain ⟨invariant, r3, r2⟩ := premise
  obtain ⟨submap, nextInv, h2, r3', r2'⟩ :=
    gcInv_moveData conf state heap0 roots0 invariant r3 r2
  exact ⟨gcMoveData conf state, rfl, submap, nextInv, h2, r3', r2'⟩

/-- Original `gc_move_refs_lemma`: scanning one reference object whose children
were already moved preserves the invariant for the updated scanned segment.
Length note: HOL is 96 lines; Lean is 19 lines plus 1028 lines of untagged
helper proofs (28 declarations, including gcInv_refs_scan_step) = 1047 lines
(about 10.9x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_refs_lemma"]
theorem gcMoveRefs_lemma {α β : Type} (state : GcState α β)
    (l : List (HeapAddress α)) (n : Nat) (b : β) (xs' : List (HeapAddress α))
    (t : List (HeapElement α β)) (state' : GcState α β) (conf : Config β)
    (heap0 : List (HeapElement α β)) (roots0 : List (HeapAddress α))
    (premise : gcInv conf state heap0 roots0 ∧
      state.r2 = .dataElement l n b :: t ∧
      gcMoveList conf state l = (xs', state') ∧
      (∀ (ptr : Nat) (u : α), .pointer ptr u ∈ l →
        isSomeDataOrForward (heapLookup ptr state.heap) ∧
          reachableAddresses roots0 heap0 ptr)) :
    gcInv conf { state' with r3 := state'.r3 ++ [.dataElement xs' n b], r2 := t }
      heap0 roots0 := by
  obtain ⟨invariant, head, run, _children⟩ := premise
  obtain ⟨next, stepRun, _, stepInv⟩ :=
    gcInv_refs_scan_step conf state heap0 roots0 l n b t invariant head
  have pairs : (addrMap (heapMap1 next.heap) l, next) = (xs', state') :=
    stepRun.symm.trans run
  cases pairs
  exact stepInv

/-- Original `gc_move_refs_thm`: reference scanning preserves the invariant,
extends the forwarding map, empties r3 and r2, and makes r1 progress when r3
was nonempty.
Length note: HOL is 77 lines; Lean is 15 lines plus 1133 lines of untagged
helper proofs (30 declarations, including gcInv_moveRefs) = 1148 lines (about
14.9x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_refs_thm"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem gcMoveRefs_thm {α β : Type} (conf : Config α) (state : GcState β α)
    (heap0 : List (HeapElement β α)) (roots0 : List (HeapAddress β))
    (invariant : gcInv conf state heap0 roots0) :
    ∃ state' : GcState β α,
      gcMoveRefs conf state = state' ∧
      (∀ (i j : Nat), (heapMap 0 state.heap).lookup i = some j →
        (heapMap 0 state'.heap).lookup i = some j) ∧
      gcInv conf state' heap0 roots0 ∧
      state'.r3 = [] ∧ state'.r2 = [] ∧
      (0 < heapLength state.r3 → heapLength state.r1 < heapLength state'.r1) := by
  obtain ⟨submap, nextInv, r3, r2, progress⟩ :=
    gcInv_moveRefs conf state heap0 roots0 invariant
  refine ⟨gcMoveRefs conf state, rfl, submap, nextInv, r3, r2, ?_⟩
  intro positive
  exact progress (Or.inl positive)

/-- Original `gc_move_loop_thm`: under the clock bound the scan loop preserves
the invariant and map extension and clears all pending reference and data
queues.
Length note: HOL is 142 lines; Lean is 14 lines plus 1563 lines of untagged
helper proofs (42 declarations, including gcInv_moveLoop) = 1577 lines (about
11.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_loop_thm"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem gcMoveLoop_thm {α β : Type} (conf : Config α) (state : GcState β α)
    (clock : Nat) (heap : List (HeapElement β α)) (roots0 : List (HeapAddress β))
    (premise : conf.limit ≤ clock + heapLength state.h1 + heapLength state.r1 ∧
      state.r2 = [] ∧ state.r3 = [] ∧ gcInv conf state heap roots0) :
    ∃ state' : GcState β α,
      gcMoveLoop conf state clock = state' ∧
      (∀ (i j : Nat), (heapMap 0 state.heap).lookup i = some j →
        (heapMap 0 state'.heap).lookup i = some j) ∧
      gcInv conf state' heap roots0 ∧
      state'.h2 = [] ∧ state'.r4 = [] ∧ state'.r3 = [] ∧ state'.r2 = [] := by
  obtain ⟨bound, r2, r3, invariant⟩ := premise
  obtain ⟨submap, nextInv, h2, r4, r3', r2'⟩ :=
    gcInv_moveLoop conf state heap roots0 clock bound r2 r3 invariant
  exact ⟨gcMoveLoop conf state clock, rfl, submap, nextInv, h2, r4, r3', r2'⟩

/-- Original `gen_gc_thm`: a well-formed input heap runs major collection to a
renamed root list, extends the forwarding map and obtains the complete final
invariant with empty pending queues.
Length note: HOL is 43 lines; Lean is 11 lines plus 1608 lines of untagged
helper proofs (43 declarations, including genGc_invariant) = 1619 lines (about
37.7x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gen_gc_thm"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem genGc_thm {α β : Type} (conf : Config α) (roots : List (HeapAddress β))
    (heap : List (HeapElement β α))
    (premise : rootsOk roots heap ∧ heapOk heap conf.limit) :
    ∃ state : GcState β α,
      genGc conf (roots, heap) = (addrMap (heapMap1 state.heap) roots, state) ∧
      (∀ (ptr : Nat) (u : β), .pointer ptr u ∈ roots →
        (heapMap 0 state.heap).lookup ptr ≠ none) ∧
      gcInv conf state heap roots ∧ state.h2 = [] ∧ state.r4 = [] ∧
      state.r3 = [] ∧ state.r2 = [] := by
  obtain ⟨rootOk, heapGood⟩ := premise
  exact genGc_invariant conf roots heap rootOk heapGood

/-- Original `gen_gc_ok`: a well-formed input heap yields an ok final state
whose assembled live heap is well-formed.
Length note: HOL is 72 lines; Lean is 15 lines plus 1927 lines of untagged
helper proofs (52 declarations, including genGc_abstract_structure) = 1942
lines (about 27.0x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gen_gc_ok"]
theorem genGc_ok {α β : Type} (conf : Config β) (roots : List (HeapAddress α))
    (heap : List (HeapElement α β))
    (premise : rootsOk roots heap ∧ heapOk heap conf.limit) :
    ∃ (state : GcState α β) (roots' : List (HeapAddress α))
      (heap' : List (HeapElement α β)),
      heap' = state.h1 ++ heapExpand state.n ++ state.r1 ∧
      genGc conf (roots, heap) = (roots', state) ∧
      state.ok = true ∧
      state.a = heapLength state.h1 ∧
      rootsOk roots' heap' ∧ heapOk heap' conf.limit := by
  obtain ⟨rootOk, heapGood⟩ := premise
  obtain ⟨roots1, state, run, ok, aEq, rootsOk', heapOk', _, _, _⟩ :=
    genGc_abstract_structure conf roots heap rootOk heapGood
  exact ⟨state, roots1, state.h1 ++ heapExpand state.n ++ state.r1, rfl, run, ok,
    aEq, rootsOk', heapOk'⟩

/-- Original `gen_gc_a`: an ok collection result ends with its allocation
pointer equal to the copied-data heap length. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gen_gc_a"]
theorem genGc_a {α β : Type} (c : Config β) (xs : List (HeapAddress α))
    (heap : List (HeapElement α β)) (ys : List (HeapAddress α)) (s1 : GcState α β)
    (premise : genGc c (xs, heap) = (ys, s1) ∧ s1.ok = true ∧
      rootsOk xs heap ∧ heapOk heap c.limit) :
    s1.a = heapLength s1.h1 := by
  obtain ⟨run, _, rootOk, heapGood⟩ := premise
  obtain ⟨state, genRun, _, invariant, h2, _, _, _⟩ :=
    genGc_thm c xs heap ⟨rootOk, heapGood⟩
  have pairs : (addrMap (heapMap1 state.heap) xs, state) = (ys, s1) :=
    genRun.symm.trans run
  obtain ⟨_, rfl⟩ := Prod.mk.inj pairs
  have allocated := invariant.1
  simp only [h2, List.append_nil] at allocated
  exact allocated.symm

end Flapjack.Compiler.Backend.GenGc
