module

public import Flapjack.Compiler.Backend.GcShared.State
public import Flapjack.HolArb

@[expose] public section

/-! Heap slicing from the shared collector development. -/
namespace Flapjack.Compiler.Backend

/-- Original `heap_split_APPEND_if`: splitting a concatenation either splits the
    prefix (carrying the suffix along) or splits the suffix at the residual
    offset (carrying the prefix along). -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_split_APPEND_if"]
theorem heapSplit_appendIf {α β : Type} (h1 : List (HeapElement α β)) (n : Nat)
    (h2 : List (HeapElement α β)) :
    heapSplit n (h1 ++ h2) =
      if n < heapLength h1 then
        (match heapSplit n h1 with
          | none => none
          | some (first, second) => some (first, second ++ h2))
      else
        (match heapSplit (n - heapLength h1) h2 with
          | none => none
          | some (first, second) => some (h1 ++ first, second)) := by
  induction h1 generalizing n with
  | nil =>
      simp [heapLength]
      cases heapSplit n h2 with
      | none => rfl
      | some pair =>
          obtain ⟨first, second⟩ := pair
          rfl
  | cons head tail ih =>
      simp only [List.cons_append]
      have hexp : heapLength (head :: tail) = elLength head + heapLength tail := by
        simp [heapLength]
      by_cases hzero : n = 0
      · subst hzero
        have hpos : 0 < heapLength (head :: tail) := by
          rw [hexp]
          have : 0 < elLength head := by
            cases head
            all_goals simp [elLength]
          omega
        simp only [heapSplit]
        rw [ite_eq_left hpos]
        rfl
      · by_cases hinside : n < elLength head
        · have hlt : n < heapLength (head :: tail) := by
            rw [hexp]
            omega
          simp only [heapSplit, hzero, hinside, hlt, ↓reduceIte]
        · have hlt : n < heapLength (head :: tail) ↔
              n - elLength head < heapLength tail := by
            rw [hexp]
            omega
          simp only [heapSplit, hzero, hinside, ↓reduceIte]
          rw [ih (n - elLength head)]
          by_cases htail : n - elLength head < heapLength tail
          · rw [ite_eq_left htail, ite_eq_left (hlt.mpr htail)]
            cases heapSplit (n - elLength head) tail with
            | none => rfl
            | some pair =>
                obtain ⟨first, second⟩ := pair
                rfl
          · have hsub : n - heapLength (head :: tail) =
                n - elLength head - heapLength tail := by
              rw [hexp]
              omega
            have hnlt : ¬ n < heapLength (head :: tail) := by
              intro h
              exact htail (hlt.mp h)
            rw [ite_eq_right htail, ite_eq_right hnlt, hsub]
            cases heapSplit (n - elLength head - heapLength tail) h2 with
            | none => rfl
            | some pair =>
                obtain ⟨first, second⟩ := pair
                rfl

/-- Original `heap_split_0`: splitting at offset zero keeps the whole heap.
HOL registers this as `[simp]`; the Lean port leaves it unregistered so the
shared collector's existing proofs do not carry unused `heapSplit` simp
arguments (two of those sites are in the DataToWord tree, which is not
modified here). -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_split_0"]
theorem heapSplit_zero {α β : Type} (heap : List (HeapElement α β)) :
    heapSplit 0 heap = some ([], heap) := by
  cases heap with
  | nil => simp [heapSplit]
  | cons head tail => simp [heapSplit]

/-- Splitting at the word length of a prefix recovers both sides.  HOL's
    `heap_split_APPEND` is already tagged in the DataToWord tree; this untagged
    copy keeps `GenGcPartial` from depending on that tree. -/
theorem heapSplit_appendAt {α β : Type} (first second : List (HeapElement α β)) :
    heapSplit (heapLength first) (first ++ second) = some (first, second) := by
  induction first with
  | nil => simp [heapLength, heapSplit_zero]
  | cons head tail ih =>
      rw [heapSplit_appendIf (head :: tail) (heapLength (head :: tail)) second]
      have hnot : ¬ heapLength (head :: tail) < heapLength (head :: tail) := by omega
      rw [ite_eq_right hnot]
      have hsub : heapLength (head :: tail) - heapLength (head :: tail) = 0 := by omega
      rw [hsub, heapSplit_zero]
      simp

/-- Drop a prefix ending at an element boundary; the source leaves an
invalid split unspecified. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_drop_def"]
noncomputable def heapDrop {α β : Type} (offset : Nat) (heap : List (HeapElement α β)) :
    List (HeapElement α β) :=
  match heapSplit offset heap with
  | none => holArb _
  | some (_, tail) => tail

/-- Take a prefix ending at an element boundary; the source leaves an
invalid split unspecified. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_take_def"]
noncomputable def heapTake {α β : Type} (offset : Nat) (heap : List (HeapElement α β)) :
    List (HeapElement α β) :=
  match heapSplit offset heap with
  | none => holArb _
  | some (head, _) => head

/-- A successful split identifies the prefix length and reconstructs the
whole heap. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_split_heap_length"]
theorem heapSplit_heapLength {α β : Type} (heap first second : List (HeapElement α β)) (offset : Nat)
    (split : heapSplit offset heap = some (first, second)) :
    heapLength first = offset ∧ heapLength (first ++ second) = heapLength heap ∧ first ++ second = heap := by
  induction heap generalizing first second offset with
  | nil =>
    simp only [heapSplit] at split
    split at split <;> simp_all [heapLength]
  | cons head tail ih =>
    simp only [heapSplit] at split
    split at split
    · simp only [Option.some.injEq, Prod.mk.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      simp_all [heapLength]
    · rename_i nonzero
      split at split
      · contradiction
      · rename_i notSmall
        cases sub : heapSplit (offset - elLength head) tail with
        | none => simp [sub] at split
        | some pair =>
          obtain ⟨first', second'⟩ := pair
          simp only [sub, Option.map_some, Option.some.injEq, Prod.mk.injEq] at split
          obtain ⟨rfl, rfl⟩ := split
          obtain ⟨prefixLen, _, reconstruct⟩ := ih first' second' _ sub
          subst tail
          simp only [heapLength, List.map_cons, List.sum_cons] at prefixLen ⊢
          refine ⟨?_, rfl, rfl⟩
          have lenPos : 0 < elLength head := by cases head <;> simp [elLength]
          omega

/-- A successful three-way split reconstructs the heap and records both
requested boundaries. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_segment_IMP"]
theorem heapSegment_imp {α β : Type} (heap : List (HeapElement α β)) (a b : Nat)
    (first middle last : List (HeapElement α β))
    (segment : heapSegment (a, b) heap = some (first, middle, last)) :
    first ++ middle ++ last = heap ∧ heapLength first = a ∧
      heapLength (first ++ middle) = b ∧ heapLength last = heapLength heap - b := by
  simp only [heapSegment] at segment
  cases firstSplit : heapSplit a heap with
  | none => simp [firstSplit] at segment
  | some pair =>
    obtain ⟨left, rest⟩ := pair
    simp only [firstSplit] at segment
    split at segment
    · contradiction
    · rename_i ordered
      cases secondSplit : heapSplit (b - heapLength left) rest with
      | none => simp [secondSplit] at segment
      | some pair =>
        obtain ⟨inside, suffix⟩ := pair
        simp only [secondSplit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at segment
        obtain ⟨rfl, rfl, rfl⟩ := segment
        obtain ⟨firstLen, _, firstHeap⟩ := heapSplit_heapLength heap left rest a firstSplit
        obtain ⟨insideLen, _, secondHeap⟩ :=
          heapSplit_heapLength rest inside suffix (b - heapLength left) secondSplit
        subst rest
        subst heap
        simp only [List.append_assoc] at ⊢
        simp only [heapLength_append] at ⊢
        refine ⟨trivial, firstLen, ?_, ?_⟩ <;> omega

end Flapjack.Compiler.Backend
