module

public import Flapjack.Misc.SetCoe
public import Flapjack.Compiler.Backend.GcShared.AddressMap
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.Misc.FiniteMapApply
public import Flapjack.Misc.PredSet

@[expose] public section

/-! Forwarding maps and heap element starting addresses. -/
namespace Flapjack.Compiler.Backend
open Flapjack

/-- Map the starting offset of each forwarding pointer to its target. Earlier
heap elements take precedence if an offset is repeated. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_map_def"
  (fmap_as_finite_support_result)]
def heapMap {α β : Type} (offset : Nat) : List (HeapElement α β) → HolFiniteMapExact Nat Nat
  | [] => HolFiniteMapExact.empty
  | .forwardPointer ptr _ len :: tail => (heapMap (offset + len + 1) tail).update (offset, ptr)
  | head :: tail => heapMap (offset + elLength head) tail

/-- Raw lookup counterpart of `heapMap`, used to check the finite-map codec. -/
def heapMapLookup {α β : Type} (offset : Nat) : List (HeapElement α β) → Nat → Option Nat
  | [] => fun _ => none
  | .forwardPointer ptr _ len :: tail => FUPDATE (heapMapLookup (offset + len + 1) tail) (offset, ptr)
  | head :: tail => heapMapLookup (offset + elLength head) tail

/-- The canonical forwarding map has the source-shaped raw lookup behavior. -/
theorem holFmapAsFiniteSupportResultWitness_heapMap {α β : Type} (offset : Nat)
    (heap : List (HeapElement α β)) (key : Nat) :
    (heapMap offset heap).lookup key = heapMapLookup offset heap key := by
  induction heap generalizing offset with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp [heapMap, heapMapLookup, HolFiniteMapExact.update, FUPDATE, ih]

/-- The forwarding map applied as HOL's total finite-map operation, kept in
HOL's lambda shape (`heap_map1 heap = (λa. heap_map 0 heap ' a)`). -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_map1_def"]
noncomputable def heapMap1 {α β : Type} (heap : List (HeapElement α β)) : Nat → Nat :=
  fun address => holFapply (heapMap 0 heap) address

/-- Starting addresses of the elements of a heap, from a given base. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_addresses_def"]
def heapAddresses {α β : Type} (offset : Nat) : List (HeapElement α β) → Nat → Prop
  | [] => fun _ => False
  | head :: tail => fun address => address = offset ∨ heapAddresses (offset + elLength head) tail address

/-- Addresses of a concatenation are the union of the two address ranges. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_addresses_APPEND"]
theorem heapAddresses_append {α β : Type} (xs ys : List (HeapElement α β)) (n : Nat) :
    heapAddresses n (xs ++ ys) =
      (fun address => heapAddresses n xs address ∨ heapAddresses (n + heapLength xs) ys address) := by
  induction xs generalizing n with
  | nil => simp [heapAddresses, heapLength]
  | cons head tail ih =>
    funext address
    simp only [List.cons_append, heapAddresses, ih, heapLength, List.map_cons, List.sum_cons]
    simp [Nat.add_assoc, or_assoc]

/-- Every element address is strictly below the end of its heap. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_addresses_LESS_heap_length"]
theorem heapAddresses_less_heapLength {α β : Type} (heap : List (HeapElement α β)) (n k : Nat)
    (member : heapAddresses n heap k) : k < n + heapLength heap := by
  induction heap generalizing n with
  | nil => simp [heapAddresses] at member
  | cons head tail ih =>
    simp only [heapAddresses] at member
    simp only [heapLength, List.map_cons, List.sum_cons]
    rcases member with rfl | member
    · have positive : 0 < elLength head := by cases head <;> simp [elLength]
      omega
    · have bound := ih (n + elLength head) member
      simp only [heapLength] at bound
      omega

/-- Every heap element address is at or above the heap's base address. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "heap_addresses_LESS"]
theorem heapAddresses_base_le {α β : Type} (heap : List (HeapElement α β)) (n k : Nat)
    (member : heapAddresses n heap k) : n ≤ k := by
  induction heap generalizing n with
  | nil => simp [heapAddresses] at member
  | cons head tail ih =>
    simp only [heapAddresses] at member
    rcases member with rfl | member
    · exact Nat.le_refl _
    · have bound := ih (n + elLength head) member
      omega

/-- Every heap member is found by lookup at some element boundary. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "MEM_IMP_heap_lookup"]
theorem mem_imp_heapLookup {α β : Type} (xs : List (HeapElement α β)) (x : HeapElement α β)
    (member : x ∈ xs) : ∃ j, heapLookup j xs = some x := by
  induction xs with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨0, by simp [heapLookup]⟩
    · obtain ⟨j, found⟩ := ih member
      have positive : 0 < elLength head := by cases head <;> simp [elLength]
      refine ⟨j + elLength head, ?_⟩
      have nonzero : j + elLength head ≠ 0 := by omega
      have notInside : ¬ j + elLength head < elLength head := by omega
      simp only [heapLookup, nonzero, ite_false, notInside, Nat.add_sub_cancel]
      exact found

/-- Original `BIJ_IMP_FLOOKUP_SOME`: a bijection out of the forwarding map's
    domain hits every key of its range at a defined lookup. -/
@[hol "cakeml/compiler/backend/gc/gen_gcScript.sml" "BIJ_IMP_FLOOKUP_SOME"]
theorem bij_imp_flookup_some {α β : Type} (s : Set Nat) (h : List (HeapElement α β)) (j : Nat)
    (premise : holBij (heapMap1 h) (heapMap 0 h).domain s ∧ j ∈ s) :
    ∃ i, (heapMap 0 h).lookup i = some j := by
  obtain ⟨_, surjective⟩ := premise.1
  obtain ⟨i, inDomain, image⟩ := surjective.2 j premise.2
  have defined : (heapMap 0 h).lookup i ≠ none := inDomain
  cases found : (heapMap 0 h).lookup i with
  | none => exact absurd found defined
  | some value =>
    have apply : holFapply (heapMap 0 h) i = value := holFapply_of_lookup found
    have step : heapMap1 h i = holFapply (heapMap 0 h) i := rfl
    rw [step, apply] at image
    exact ⟨i, by rw [found, image]⟩

end Flapjack.Compiler.Backend
