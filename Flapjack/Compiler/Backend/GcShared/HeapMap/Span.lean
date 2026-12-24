module

public import Flapjack.Compiler.Backend.GcShared.HeapMap.Properties
public import Flapjack.FiniteMap.UnionExact
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Heap spans and forwarding maps

Concatenation of heaps, the forwarding map's end offset, and the cardinality of
a heap's starting addresses. This module needs the left-biased union and
`Set.ncard`, so it is kept separate from the widely imported
`HeapMap.Properties` module.
-/

namespace Flapjack.Compiler.Backend
open Flapjack

/-- Updating an entry after a union equals updating the left operand first:
both sides give the new entry at the updated key and the union elsewhere. -/
private theorem union_update_entry {α β : Type} [BEq α] [LawfulBEq α]
    (left right : HolFiniteMapExact α β) (entry : α × β) :
    (left.union right).update entry = (left.update entry).union right := by
  apply HolFiniteMapExact.ext_lookup
  intro key
  by_cases same : entry.1 == key
  · simp [HolFiniteMapExact.lookup_union, HolFiniteMapExact.lookup_update, FUPDATE, same]
  · simp [HolFiniteMapExact.lookup_union, HolFiniteMapExact.lookup_update, FUPDATE, same]

/-- Concatenating heaps unions their forwarding maps, the second map starting at
    the end of the first heap. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_map_APPEND"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem heapMap_append {α β : Type} (xs : List (HeapElement α β)) (n : Nat)
    (ys : List (HeapElement α β)) :
    heapMap n (xs ++ ys) = (heapMap n xs).union (heapMap (n + heapLength xs) ys) := by
  induction xs generalizing n with
  | nil =>
    apply HolFiniteMapExact.ext_lookup
    intro key
    simp [heapMap, heapLength]
  | cons head tail ih =>
    cases head with
    | unused len =>
      have step := ih (n + elLength (.unused len : HeapElement α β))
      simp only [List.cons_append, heapMap, elLength, heapLength, List.map_cons, List.sum_cons]
        at step ⊢
      rw [step]
      have offsetEq : n + (len + 1) + (tail.map elLength).sum =
          n + ((len + 1) + (tail.map elLength).sum) := by omega
      rw [offsetEq]
    | dataElement pointers len payload =>
      have step := ih (n + elLength (.dataElement pointers len payload : HeapElement α β))
      simp only [List.cons_append, heapMap, elLength, heapLength, List.map_cons, List.sum_cons]
        at step ⊢
      rw [step]
      have offsetEq : n + (len + 1) + (tail.map elLength).sum =
          n + ((len + 1) + (tail.map elLength).sum) := by omega
      rw [offsetEq]
    | forwardPointer ptr value len =>
      have step := ih (n + len + 1)
      simp only [List.cons_append, heapMap, elLength, heapLength, List.map_cons, List.sum_cons]
        at step ⊢
      rw [step]
      have offsetEq : n + len + 1 + (tail.map elLength).sum =
          n + ((len + 1) + (tail.map elLength).sum) := by omega
      rw [offsetEq]
      exact union_update_entry _ _ (n, ptr)

/-- General form of `FDOM_heap_map`: no heap end offset is in the forwarding map's
    domain, for any base offset. -/
private theorem fdom_heapMap_general {α β : Type} (xs : List (HeapElement α β)) (n : Nat) :
    n + heapLength xs ∉ (heapMap n xs).domain := by
  induction xs generalizing n with
  | nil => simp [heapMap, heapLength, HolFiniteMapExact.domain]
  | cons head tail ih =>
    cases head with
    | unused len =>
      have step := ih (n + elLength (.unused len : HeapElement α β))
      simp only [heapMap, elLength, heapLength, List.map_cons, List.sum_cons,
        HolFiniteMapExact.domain, Set.mem_ofPred_eq] at step ⊢
      have offsetEq : n + (len + 1) + (tail.map elLength).sum =
          n + ((len + 1) + (tail.map elLength).sum) := by omega
      rw [offsetEq] at step
      exact step
    | dataElement pointers len payload =>
      have step := ih (n + elLength (.dataElement pointers len payload : HeapElement α β))
      simp only [heapMap, elLength, heapLength, List.map_cons, List.sum_cons,
        HolFiniteMapExact.domain, Set.mem_ofPred_eq] at step ⊢
      have offsetEq : n + (len + 1) + (tail.map elLength).sum =
          n + ((len + 1) + (tail.map elLength).sum) := by omega
      rw [offsetEq] at step
      exact step
    | forwardPointer ptr value len =>
      have step := ih (n + len + 1)
      simp only [heapMap, elLength, heapLength, List.map_cons, List.sum_cons,
        HolFiniteMapExact.domain, Set.mem_ofPred_eq, HolFiniteMapExact.lookup_update, FUPDATE]
        at step ⊢
      have offsetEq : n + len + 1 + (tail.map elLength).sum =
          n + ((len + 1) + (tail.map elLength).sum) := by omega
      rw [offsetEq] at step
      simp at step ⊢
      exact step

/-- The end of a heap is never the starting offset of a forwarding pointer, so it
    is absent from the forwarding map's domain. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "FDOM_heap_map"
  (fmap_as_finite_support_result_observations := [heapMap])]
theorem fdom_heapMap {α β : Type} (xs : List (HeapElement α β)) :
    heapLength xs ∉ (heapMap 0 xs).domain := by
  simpa using fdom_heapMap_general xs 0

/-- The starting addresses of a heap form a finite set. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "FINITE_heap_addresses"]
theorem finite_heapAddresses {α β : Type} (xs : List (HeapElement α β)) (n : Nat) :
    Set.Finite (Set.ofPred (heapAddresses n xs)) := by
  induction xs generalizing n with
  | nil => exact Set.finite_empty
  | cons head tail ih =>
    let rest : Set Nat := Set.ofPred (heapAddresses (n + elLength head) tail)
    show Set.Finite (insert n rest)
    exact (ih (n + elLength head)).insert n

/-- A heap has exactly one starting address per element. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "CARD_heap_addresses"]
theorem card_heapAddresses {α β : Type} (xs : List (HeapElement α β)) (n : Nat) :
    Set.ncard (Set.ofPred (heapAddresses n xs)) = xs.length := by
  induction xs generalizing n with
  | nil => exact Set.ncard_empty ℕ
  | cons head tail ih =>
    let rest : Set Nat := Set.ofPred (heapAddresses (n + elLength head) tail)
    have positive : 0 < elLength head := by
      cases head
      all_goals simp [elLength]
    have notMem : n ∉ rest := by
      intro member
      have base := heapAddresses_base_le tail (n + elLength head) n member
      omega
    have finite : rest.Finite := finite_heapAddresses tail (n + elLength head)
    have step := Set.ncard_insert_of_notMem notMem finite
    have restCard : rest.ncard = tail.length := ih (n + elLength head)
    rw [show Set.ofPred (heapAddresses n (head :: tail)) = insert n rest from rfl]
    rw [step, restCard]
    simp

end Flapjack.Compiler.Backend
