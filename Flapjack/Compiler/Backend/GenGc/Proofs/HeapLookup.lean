module

public import Flapjack.Compiler.Backend.GcShared
public import Flapjack.Compiler.Backend.GcShared.HeapMap
public import Flapjack.Compiler.Backend.GcShared.Reachability
public import Flapjack.Compiler.Backend.GcShared.Reachability

@[expose] public section

/-! Heap lookup over concatenation in the generational collector. -/
namespace Flapjack.Compiler.Backend.GenGc
open Flapjack Flapjack.Compiler.Backend

/-- A lookup selects the side containing its heap-word offset. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_APPEND"]
theorem heapLookup_append {α β : Type} (offset : Nat) (first second : List (HeapElement α β)) :
    heapLookup offset (first ++ second) =
      if offset < heapLength first then heapLookup offset first else heapLookup (offset - heapLength first) second := by
  induction first generalizing offset with
  | nil => simp [heapLength]
  | cons head tail ih =>
    simp only [List.cons_append, heapLength, List.map_cons, List.sum_cons]
    by_cases zero : offset = 0
    · subst offset
      have positive : 0 < elLength head := by cases head <;> simp [elLength]
      have under : 0 < elLength head + (tail.map elLength).sum := by omega
      simp [heapLookup, under]
    · by_cases inside : offset < elLength head
      · have under : offset < elLength head + (tail.map elLength).sum := by omega
        simp [heapLookup, zero, inside, under]
      · have relation : offset < elLength head + (tail.map elLength).sum ↔
            offset - elLength head < (tail.map elLength).sum := by omega
        by_cases below : offset - elLength head < (tail.map elLength).sum
        · have under : offset < elLength head + (tail.map elLength).sum := relation.mpr below
          simp only [heapLookup, zero, ite_false, inside, under, ite_true, ih, heapLength, below]
        · have under : ¬offset < elLength head + (tail.map elLength).sum := by
            intro h; exact below (relation.mp h)
          simp only [heapLookup, zero, ite_false, inside, under, ih, heapLength, below, Nat.sub_sub]

/-- Every successful lookup is at an element starting address. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_IMP_heap_addresses"]
theorem heapLookup_imp_heapAddresses {α β : Type} (xs : List (HeapElement α β)) (n : Nat)
    (x : HeapElement α β) (found : heapLookup n xs = some x) : heapAddresses 0 xs n := by
  obtain ⟨before, after, rfl, rfl⟩ := heapLookup_split xs n x found
  rw [heapAddresses_append]
  simp [heapAddresses]

/-- Original gen_gcScript `heap_lookup_EXTEND`: the same statement as the
    gc_shared rule, carried under the gen_gc HOL name. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_EXTEND"]
theorem heapLookup_extend' {α β : Type} (xs : List (HeapElement α β)) (n : Nat)
    (ys : List (HeapElement α β)) (x : HeapElement α β) (found : heapLookup n xs = some x) :
    heapLookup n (xs ++ ys) = some x := by
  have under : n < heapLength xs := heapLookup_less xs n x found
  rw [heapLookup_append]
  simp [under, found]

/-- Original `LESS_IMP_heap_lookup`: a lookup below the prefix length stays in
    the prefix. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "LESS_IMP_heap_lookup"]
theorem heapLookup_less_append {α β : Type} (xs : List (HeapElement α β)) (j : Nat)
    (ys : List (HeapElement α β)) (under : j < heapLength xs) :
    heapLookup j (xs ++ ys) = heapLookup j xs := by
  rw [heapLookup_append]
  simp [under]

/-- Original `heap_lookup_IMP_MEM`: a successful lookup returns a member. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_IMP_MEM"]
theorem heapLookup_mem {α β : Type} (xs : List (HeapElement α β)) (n : Nat)
    (y : HeapElement α β) (found : heapLookup n xs = some y) : y ∈ xs := by
  obtain ⟨before, after, rfl, _⟩ := heapLookup_split xs n y found
  simp

/-- Original `heap_lookup_LENGTH`: the boundary after a prefix is its next
    element. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_LENGTH"]
theorem heapLookup_length_append {α β : Type} (xs : List (HeapElement α β))
    (x : HeapElement α β) (ys : List (HeapElement α β)) (l : Nat)
    (same : heapLength xs = l) : heapLookup l (xs ++ x :: ys) = some x := by
  subst l
  rw [heapLookup_append]
  simp only [Nat.lt_irrefl, ite_false, Nat.sub_self]
  simp [heapLookup]

/-- Original `IMP_reachable_addresses`: a pointer stored in a reachable data
    element is itself reachable. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "IMP_reachable_addresses"]
theorem impReachableAddresses {α β γ : Type} (roots0 : List (HeapAddress α))
    (heap0 : List (HeapElement β γ)) (i ptr : Nat) (u : β) (xs : List (HeapAddress β))
    (l : Nat) (d : γ)
    (h : reachableAddresses roots0 heap0 i ∧ HeapAddress.pointer ptr u ∈ xs ∧
      heapLookup i heap0 = some (HeapElement.dataElement xs l d)) :
    reachableAddresses roots0 heap0 ptr := by
  obtain ⟨reach, mem, found⟩ := h
  obtain ⟨value, source, root, path⟩ := reach
  exact ⟨value, source, root,
    Relation.ReflTransGen.trans path (Relation.ReflTransGen.single ⟨xs, l, d, u, found, mem⟩)⟩

/-- Original `gc_forward_ptr_ok`: a successful forwarding-pointer write can only
    happen when the incoming status is true. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "gc_forward_ptr_ok"]
theorem gcForwardPtr_ok {α β : Type} (heap : List (HeapElement α β)) (n : Nat)
    (a : Nat) (d : α) (c : Bool) (x : List (HeapElement α β)) :
    gcForwardPtr n heap a d c = (x, true) → c = true := by
  induction heap generalizing n x with
  | nil =>
      intro h
      simp [gcForwardPtr] at h
  | cons head tail ih =>
      intro h
      simp only [gcForwardPtr] at h
      split at h
      · have both := (Prod.mk.inj h).2
        rw [Bool.and_eq_true] at both
        exact both.2
      · split at h
        · exact absurd (Prod.mk.inj h).2 (by simp)
        · cases hrec : gcForwardPtr (n - elLength head) tail a d c with
          | mk ys ok =>
              rw [hrec] at h
              have flag : ok = true := (Prod.mk.inj h).2
              subst ok
              exact ih (n - elLength head) ys hrec

/-- Original `heap_lookup_LENGTH`: the element starting at the prefix length. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_LENGTH"]
theorem heapLookup_length {α β : Type} (xs : List (HeapElement α β)) (x : HeapElement α β)
    (ys : List (HeapElement α β)) (l : Nat) (h : heapLength xs = l) :
    heapLookup l (xs ++ x :: ys) = some x := by
  induction xs generalizing l with
  | nil =>
    simp only [heapLength, List.nil_append] at h ⊢
    subst h
    simp [heapLookup]
  | cons head tail ih =>
    rw [heapLookup_append]
    have hl : heapLength (head :: tail) = l := by
      simp only [heapLength, List.map_cons, List.sum_cons] at h ⊢
      exact h
    have notBelow : ¬ l < heapLength (head :: tail) := by
      rw [hl]
      omega
    have zero : l - heapLength (head :: tail) = 0 := by
      rw [hl]
      omega
    simp only [notBelow, ite_false, zero]
    simp [heapLookup]

/-- Original gen_gcScript `heap_lookup_IMP_heap_addresses_GEN`: a successful
    lookup at a relative offset addresses the base-shifted start. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_IMP_heap_addresses_GEN"]
theorem heapLookup_imp_heapAddresses_gen {α β : Type} (xs : List (HeapElement α β))
    (n : Nat) (x : HeapElement α β) (j : Nat) (found : heapLookup j xs = some x) :
    heapAddresses n xs (n + j) := by
  obtain ⟨before, after, rfl, rfl⟩ := heapLookup_split xs j x found
  rw [Flapjack.Compiler.Backend.heapAddresses_append]
  exact Or.inr (by simp [heapAddresses])

/-- Original `heap_lookup_AND_APPEND_IMP`: appending a heap does not change a
    successful lookup. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_AND_APPEND_IMP"]
theorem heapLookup_and_append_imp {α β : Type} (xs : List (HeapElement α β)) (n : Nat)
    (ys : List (HeapElement α β)) (d d1 : HeapElement α β)
    (h : heapLookup n xs = some d ∧ heapLookup n (xs ++ ys) = some d1) : d1 = d := by
  obtain ⟨first, second⟩ := h
  have under := heapLookup_less xs n d first
  simp [heapLookup_append, under, first] at second
  exact second.symm

/-- Original `heap_lookup_AND_PREPEND_IMP`: looking up the same element after a
    prepended heap keeps its value. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_AND_PREPEND_IMP"]
theorem heapLookup_and_prepend_imp {α β : Type} (n : Nat)
    (xs ys : List (HeapElement α β)) (d d1 : HeapElement α β)
    (h : heapLookup n ys = some d ∧
      heapLookup (heapLength xs + n) (xs ++ ys) = some d1) : d1 = d := by
  obtain ⟨first, second⟩ := h
  have notBelow : ¬ (heapLength xs + n < heapLength xs) := by omega
  have sub : heapLength xs + n - heapLength xs = n := by omega
  simp [heapLookup_append, notBelow, sub, first] at second
  exact second.symm

/-- Original `heap_lookup_CONS_IMP`: prepending one element shifts its lookup
    offset by that element's length. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_CONS_IMP"]
theorem heapLookup_cons_imp {α β : Type} (j : Nat) (ys : List (HeapElement α β))
    (z x : HeapElement α β) (found : heapLookup j ys = some z) :
    heapLookup (j + heapLength [x]) (x :: ys) = some z := by
  change heapLookup (j + heapLength [x]) ([x] ++ ys) = some z
  rw [heapLookup_append]
  have notBelow : ¬ (j + heapLength [x] < heapLength [x]) := by omega
  have sub : j + heapLength [x] - heapLength [x] = j := by omega
  simp [notBelow, sub, found]

/-- Original `heap_lookup_PREPEND_EXTEND`: shifting a lookup by a prepended
    heap keeps its element. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_lookup_PREPEND_EXTEND"]
theorem heapLookup_prepend_extend {α β : Type} (xs : List (HeapElement α β))
    (j : Nat) (ys : List (HeapElement α β)) (z : HeapElement α β)
    (found : heapLookup j ys = some z) :
    heapLookup (heapLength xs + j) (xs ++ ys) = some z := by
  rw [heapLookup_append]
  have notBelow : ¬ (heapLength xs + j < heapLength xs) := by omega
  have sub : heapLength xs + j - heapLength xs = j := by omega
  simp [notBelow, sub, found]

/-- Original `GREATER_IMP_heap_lookup`: a lookup beyond the first heap's end is
    relative to the second heap. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "GREATER_IMP_heap_lookup"]
theorem heapLookup_greater_imp {α β : Type} (ys xs : List (HeapElement α β)) (j : Nat)
    (bound : heapLength (xs ++ ys) ≤ j + heapLength ys) :
    heapLookup j (xs ++ ys) = heapLookup (j - heapLength xs) ys := by
  rw [heapLookup_append]
  have lengths := heapLength_append xs ys
  have notBelow : ¬ j < heapLength xs := by omega
  simp [notBelow]

/-- Original gen_gcScript `heap_addresses_APPEND`: the same statement as the
    gc_shared rule, carried under the gen_gc HOL name. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_addresses_APPEND"]
theorem heapAddresses_append' {α β : Type} (xs ys : List (HeapElement α β)) (n : Nat) :
    heapAddresses n (xs ++ ys) =
      (fun address => heapAddresses n xs address ∨
        heapAddresses (n + heapLength xs) ys address) :=
  Flapjack.Compiler.Backend.heapAddresses_append xs ys n

/-- Original `heap_addresses_APPEND_IN`: membership distributes into the two
    concatenated heaps with the base shifted by the first length. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "heap_addresses_APPEND_IN"]
theorem heapAddresses_append_in {α β : Type} (xs ys : List (HeapElement α β))
    (n j : Nat) (member : heapAddresses n (xs ++ ys) j) :
    heapAddresses n xs j ∨ heapAddresses (n + heapLength xs) ys j := by
  have eq := congrFun (Flapjack.Compiler.Backend.heapAddresses_append xs ys n) j
  exact eq.mp member

/-- Original `NOT_IN_heap_addresses`: a heap's end is not one of its element
    starting addresses. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "NOT_IN_heap_addresses"]
theorem not_in_heapAddresses_self {α β : Type} (xs : List (HeapElement α β)) (n : Nat) :
    ¬ heapAddresses n xs (n + heapLength xs) := by
  intro member
  have bound := heapAddresses_less_heapLength xs n (n + heapLength xs) member
  omega

/-- Original `NOT_IN_heap_addresses_gt`: an address past the heap end is not a
    heap address. The third HOL variable has an independent unused type. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "NOT_IN_heap_addresses_gt"]
theorem not_in_heapAddresses_gt {α β γ : Type} (xs : List (HeapElement α β))
    (m : Nat) (_n : γ) (p : Nat) (bound : heapLength xs + p ≤ m) :
    ¬ heapAddresses p xs m := by
  intro member
  have lower := heapAddresses_base_le xs p m member
  have upper := heapAddresses_less_heapLength xs p m member
  omega

/-- Original `IN_heap_addresses_LESS`: a heap address lies in the heap's base
    and length interval. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "IN_heap_addresses_LESS"]
theorem in_heapAddresses_less {α β : Type} (heap : List (HeapElement α β))
    (n k : Nat) (member : heapAddresses k heap n) :
    k ≤ n ∧ n < k + heapLength heap :=
  ⟨heapAddresses_base_le heap k n member, heapAddresses_less_heapLength heap k n member⟩

/-- Original `FILTER_isForward_heap_expand_lemma`: expanded free space contains
    no forwarding pointer. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "FILTER_isForward_heap_expand_lemma"]
theorem filter_heapExpand_isForward {α β : Type} (n : Nat) :
    (heapExpand n : List (HeapElement α β)).filter isForwardPointer = [] := by
  cases n with
  | zero => simp [heapExpand]
  | succ k => simp [heapExpand, isForwardPointer]

end Flapjack.Compiler.Backend.GenGc
