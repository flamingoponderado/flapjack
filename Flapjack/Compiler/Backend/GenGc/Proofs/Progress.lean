module

public import Flapjack.Compiler.Backend.GenGc
public import Flapjack.Compiler.Backend.GcShared.ForwardPtr

@[expose] public section

/-! Success preservation for the major collector. -/
namespace Flapjack.Compiler.Backend.GenGc

/-- A successful root move started from a successful state. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_ok"]
theorem gcMove_ok {α β : Type} (conf : Config β) (state state1 : GcState α β)
    (root root1 : HeapAddress α)
    (h : gcMove conf state root = (root1, state1) ∧ state1.ok = true) : state.ok = true := by
  obtain ⟨run, ok⟩ := h
  cases root with
  | data value =>
    simp only [gcMove, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact ok
  | pointer ptr value =>
    cases found : heapLookup ptr state.heap with
    | none => simp [gcMove, found, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; simp at ok
    | some element =>
      cases element with
      | unused len => simp [gcMove, found, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; simp at ok
      | forwardPointer dest old len =>
        simp [gcMove, found, Prod.mk.injEq] at run
        obtain ⟨_, rfl⟩ := run
        exact ok
      | dataElement xs len payload =>
        have forwardOk (address : Nat) :
            (gcForwardPtr ptr state.heap address value (state.ok && decide (len + 1 ≤ state.n))).2 = true →
              state.ok = true := by
          cases forward : gcForwardPtr ptr state.heap address value (state.ok && decide (len + 1 ≤ state.n)) with
          | mk heap1 status =>
            intro statusTrue
            change status = true at statusTrue
            subst status
            have check := gcForwardPtr_ok state.heap ptr address value
              (state.ok && decide (len + 1 ≤ state.n)) heap1 forward
            simp only [Bool.and_eq_true] at check
            exact check.1
        cases isRef : conf.isRef payload <;> simp only [gcMove, found, isRef, Bool.false_eq_true,
          ↓reduceIte] at run
        all_goals simp only [Prod.mk.injEq] at run
        all_goals obtain ⟨_, rfl⟩ := run
        all_goals exact forwardOk _ ok

/-- A successful root-list move started from a successful state. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_list_ok"]
theorem gcMoveList_ok {α β : Type} (conf : Config β) (roots roots1 : List (HeapAddress α))
    (state state1 : GcState α β) (run : gcMoveList conf state roots = (roots1, state1))
    (ok : state1.ok = true) : state.ok = true := by
  induction roots generalizing state roots1 state1 with
  | nil =>
    simp only [gcMoveList, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact ok
  | cons root roots ih =>
    simp only [gcMoveList] at run
    generalize headRun : gcMove conf state root = headResult at run
    rcases headResult with ⟨root1, middle⟩
    generalize tailRun : gcMoveList conf middle roots = tailResult at run
    rcases tailResult with ⟨tail, final⟩
    simp only [Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact gcMove_ok conf state middle root root1
      ⟨headRun, ih (state := middle) (roots1 := tail) (state1 := final) tailRun ok⟩

/-- Root traversal preserves the number of roots, including failed runs. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_list_length"]
theorem gcMoveList_length {α β : Type} (conf : Config β) (roots roots1 : List (HeapAddress α))
    (state state1 : GcState α β) (run : gcMoveList conf state roots = (roots1, state1)) :
    roots1.length = roots.length := by
  induction roots generalizing roots1 state state1 with
  | nil => simp [gcMoveList, Prod.mk.injEq] at run; obtain ⟨rfl, _⟩ := run; rfl
  | cons root roots ih =>
    simp only [gcMoveList] at run
    generalize headRun : gcMove conf state root = headResult at run
    rcases headResult with ⟨root1, middle⟩
    generalize tailRun : gcMoveList conf middle roots = tailResult at run
    rcases tailResult with ⟨tail, final⟩
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    simp only [List.length_cons]
    rw [ih tail middle final tailRun]

/-- A major collection returns one root for each input root. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gen_gc_LENGTH"]
theorem genGc_length {α β : Type} (conf : Config β) (roots roots1 : List (HeapAddress α))
    (heap : List (HeapElement α β)) (state : GcState α β)
    (run : genGc conf (roots, heap) = (roots1, state)) : roots1.length = roots.length := by
  simp only [genGc] at run
  generalize moved : gcMoveList conf _ roots = result at run
  rcases result with ⟨roots2, state2⟩
  simp only [Prod.mk.injEq] at run
  obtain ⟨rfl, _⟩ := run
  exact gcMoveList_length conf roots roots2 _ state2 moved

/-- A successful reference scan started from a successful state. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_refs_ok"]
theorem gcMoveRefs_ok {α β : Type} (conf : Config β) (state : GcState α β)
    (ok : (gcMoveRefs conf state).ok = true) : state.ok = true := by
  induction state using gcMoveRefs.induct conf with
  | case1 state empty =>
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status heap heap0 =>
      simp only at empty
      subst r2
      rw [gcMoveRefs] at ok
      exact ok
  | case2 state tail roots len payload refs roots1 middle move refsAgain ih =>
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status heap heap0 =>
      simp only at refs
      subst r2
      rw [gcMoveRefs] at ok
      simp only [move] at ok
      have middleOk := ih ok
      exact gcMoveList_ok conf roots roots1 _ middle move middleOk
  | case3 state head tail refs refsAgain notData =>
    cases head with
    | unused len =>
      cases state with
      | mk old h1 h2 r4 r3 r2 r1 a n status heap heap0 =>
        simp only at refs
        subst r2
        rw [gcMoveRefs] at ok
        contradiction
    | forwardPointer ptr value len =>
      cases state with
      | mk old h1 h2 r4 r3 r2 r1 a n status heap heap0 =>
        simp only at refs
        subst r2
        rw [gcMoveRefs] at ok
        contradiction
    | dataElement roots len payload =>
      exact False.elim (notData roots len payload refs rfl (by rfl))

/-- A successful data scan started from a successful state. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_data_ok"]
theorem gcMoveData_ok {α β : Type} (conf : Config β) (state : GcState α β)
    (ok : (gcMoveData conf state).ok = true) : state.ok = true := by
  classical
  induction state using gcMoveData.induct conf with
  | case1 state empty => rw [gcMoveData] at ok; simpa [empty] using ok
  | case2 state head tail heap over => rw [gcMoveData] at ok; simp [heap, over] at ok
  | case3 state tail roots len payload roots1 middle move heap bounded flag ih =>
    cases state with
    | mk old h1 h2 r4 r3 r2 r1 a n status origHeap heap0 =>
      simp only at heap
      subst h2
      rw [gcMoveData] at ok
      simp only [bounded, ↓reduceIte, move] at ok
      have check := ih ok
      dsimp only [flag] at check
      simp only [Bool.and_eq_true] at check
      exact gcMoveList_ok conf roots roots1 _ middle move check.1.1
  | case4 state head tail heap bounded notData =>
    cases head with
    | unused len => rw [gcMoveData] at ok; simp [heap, bounded] at ok
    | forwardPointer ptr value len => rw [gcMoveData] at ok; simp [heap, bounded] at ok
    | dataElement roots len payload => exact False.elim (notData roots len payload rfl)

/-- A successful data scan has processed all pending data objects. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_data_h2"]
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

/-- A successful major collection loop started from a successful state. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_loop_ok"]
theorem gcMoveLoop_ok {α β : Type} (conf : Config β) (state : GcState α β)
    (clock : Nat) (ok : (gcMoveLoop conf state clock).ok = true) : state.ok = true := by
  classical
  induction clock generalizing state with
  | zero =>
    rw [gcMoveLoop] at ok
    split at ok
    · split at ok <;> simp_all
    · simp at ok
  | succ clock ih =>
    rw [gcMoveLoop] at ok
    split at ok
    · split at ok
      · exact ok
      · exact gcMoveData_ok conf state (ih _ (by simpa using ok))
    · exact gcMoveRefs_ok conf { state with r2 := state.r4, r4 := [] }
        (ih _ (by simpa using ok))

/-- A root move leaves the reference stack `r1` unchanged. -/
private theorem gcMove_r1 {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) : (gcMove conf state root).2.r1 = state.r1 := by
  cases root with
  | data value => rfl
  | pointer ptr value =>
    cases found : heapLookup ptr state.heap with
    | none => simp [gcMove, found]
    | some element =>
      cases element
      all_goals simp [gcMove, found]
      split
      all_goals rfl

/-- A root move leaves the reference stack `r2` unchanged. -/
private theorem gcMove_r2 {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) : (gcMove conf state root).2.r2 = state.r2 := by
  cases root with
  | data value => rfl
  | pointer ptr value =>
    cases found : heapLookup ptr state.heap with
    | none => simp [gcMove, found]
    | some element =>
      cases element
      all_goals simp [gcMove, found]
      split
      all_goals rfl

/-- A root move leaves the reference stack `r3` unchanged. -/
private theorem gcMove_r3 {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) : (gcMove conf state root).2.r3 = state.r3 := by
  cases root with
  | data value => rfl
  | pointer ptr value =>
    cases found : heapLookup ptr state.heap with
    | none => simp [gcMove, found]
    | some element =>
      cases element
      all_goals simp [gcMove, found]
      split
      all_goals rfl

/-- A root move only appends to the copied heap `h2`. -/
private theorem gcMove_h2_prefix {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) : List.IsPrefix state.h2 (gcMove conf state root).2.h2 := by
  cases root with
  | data value => simp [gcMove]
  | pointer ptr value =>
    cases found : heapLookup ptr state.heap with
    | none => simp [gcMove, found]
    | some element =>
      cases element
      all_goals simp [gcMove, found]
      split
      all_goals simp

/-- A root move only pushes onto the reference queue `r4`. -/
private theorem gcMove_r4_suffix {α β : Type} (conf : Config β) (state : GcState α β)
    (root : HeapAddress α) : List.IsSuffix state.r4 (gcMove conf state root).2.r4 := by
  cases root with
  | data value => simp [gcMove]
  | pointer ptr value =>
    cases found : heapLookup ptr state.heap with
    | none => simp [gcMove, found]
    | some element =>
      cases element
      all_goals simp [gcMove, found]
      split
      all_goals simp [List.suffix_cons]

/-- Original `gc_move_IMP`: moving one root preserves the copied bookkeeping
fields and only extends the copied heap and reference queue.
Length note: HOL is 23 lines; Lean is 14 lines plus 60 lines of untagged
helper proofs (5 declarations, including gcMove_r3) = 74 lines (about 3.2x,
disclosed over 2x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_IMP"]
theorem gcMove_imp {α β : Type} (x x' : HeapAddress α)
    (state state' : GcState α β) (conf : Config β)
    (run : gcMove conf state x = (x', state')) :
    state.h1 = state'.h1 ∧ state.r3 = state'.r3 ∧ state.r2 = state'.r2 ∧
      state.r1 = state'.r1 ∧ List.IsPrefix state.h2 state'.h2 ∧
      List.IsSuffix state.r4 state'.r4 := by
  have h1 := gcMove_h1 conf state x
  have r3 := gcMove_r3 conf state x
  have r2 := gcMove_r2 conf state x
  have r1 := gcMove_r1 conf state x
  have h2p := gcMove_h2_prefix conf state x
  have r4s := gcMove_r4_suffix conf state x
  simp only [run] at h1 r3 r2 r1 h2p r4s
  exact ⟨h1.symm, r3.symm, r2.symm, r1.symm, h2p, r4s⟩

/-- Original `gc_move_list_APPEND_lemma`: a root-list traversal appends some
heap elements to h2 and prepends some to r4.
Length note: HOL is 10 lines; Lean is 11 lines (about 1.1x). -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_list_APPEND_lemma"]
theorem gcMoveList_append_lemma {α β : Type} (ys : List (HeapAddress α))
    (state : GcState α β) (conf : Config β) (ys' : List (HeapAddress α))
    (state' : GcState α β) (run : gcMoveList conf state ys = (ys', state')) :
    ∃ (h2' : List (HeapElement α β)) (r4' : List (HeapElement α β)),
      state'.h2 = state.h2 ++ h2' ∧ state'.r4 = r4' ++ state.r4 := by
  rw [gcMoveList_alt] at run
  generalize moved : gcMoveList conf { state with h2 := [], r4 := [] } ys = result at run
  rcases result with ⟨roots1, state1⟩
  simp only at run
  obtain ⟨_, rfl⟩ := run
  exact ⟨state1.h2, state1.r4, rfl, rfl⟩

/-- Original `gc_move_list_IMP`: moving roots touches only the copied heap,
    its scan queues and the collector bookkeeping. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_list_IMP"]
theorem gcMoveList_imp {α β : Type} (roots roots' : List (HeapAddress α))
    (state state' : GcState α β) (conf : Config β)
    (run : gcMoveList conf state roots = (roots', state')) :
    state.h1 = state'.h1 ∧ state.r3 = state'.r3 ∧ state.r2 = state'.r2 ∧
      state.r1 = state'.r1 ∧ List.IsPrefix state.h2 state'.h2 ∧
      List.IsSuffix state.r4 state'.r4 := by
  induction roots generalizing state roots' state' with
  | nil =>
    simp only [gcMoveList, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩
  | cons root roots ih =>
    simp only [gcMoveList] at run
    generalize headRun : gcMove conf state root = headResult at run
    rcases headResult with ⟨root1, middle⟩
    generalize tailRun : gcMoveList conf middle roots = tailResult at run
    rcases tailResult with ⟨tail, final⟩
    simp only [Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    have rest := ih (state := middle) (roots' := tail) (state' := final) tailRun
    have h1Step : middle.h1 = state.h1 := by
      have step := gcMove_h1 conf state root
      rw [headRun] at step
      exact step
    have r3Step : middle.r3 = state.r3 := by
      have step := gcMove_r3 conf state root
      rw [headRun] at step
      exact step
    have r2Step : middle.r2 = state.r2 := by
      have step := gcMove_r2 conf state root
      rw [headRun] at step
      exact step
    have r1Step : middle.r1 = state.r1 := by
      have step := gcMove_r1 conf state root
      rw [headRun] at step
      exact step
    have h2Step : List.IsPrefix state.h2 middle.h2 := by
      have step := gcMove_h2_prefix conf state root
      rw [headRun] at step
      exact step
    have r4Step : List.IsSuffix state.r4 middle.r4 := by
      have step := gcMove_r4_suffix conf state root
      rw [headRun] at step
      exact step
    exact ⟨h1Step.symm.trans rest.1, r3Step.symm.trans rest.2.1,
      r2Step.symm.trans rest.2.2.1, r1Step.symm.trans rest.2.2.2.1,
      h2Step.trans rest.2.2.2.2.1, r4Step.trans rest.2.2.2.2.2⟩

/-- Original `gc_move_list_heap_length`: moving roots never shrinks h1 or r1. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_move_list_heap_length"]
theorem gcMoveList_heapLength' {α β : Type} (conf : Config α)
    (state state' : GcState β α) (xs ys : List (HeapAddress β))
    (run : gcMoveList conf state xs = (ys, state')) :
    heapLength state.h1 ≤ heapLength state'.h1 ∧
      heapLength state.r1 ≤ heapLength state'.r1 := by
  have imp := gcMoveList_imp xs ys state state' conf run
  simp [imp.1, imp.2.2.2.1]

end Flapjack.Compiler.Backend.GenGc
