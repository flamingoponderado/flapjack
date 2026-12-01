module

public import Flapjack.HolRef

@[expose] public section

/-!
Exact port of HOL `misc$bytes_in_memory_def`
(`cakeml/misc/miscScript.sml:4176-4180`), used by the targetSem machine
prerequisites (`encoded_bytes_in_mem`, `is_valid_mapped_read/write`).

The recursive clause is `bytes_in_memory a ((x:word8)::xs) m dm <=>
(m a = x) /\ a IN dm /\ bytes_in_memory (a + 1w) xs m dm`, so the Lean
renderer checks the byte value and domain membership at `a` and recurses
at `a + 1`.
-/

namespace Flapjack

/-- Exact HOL `bytes_in_memory_def`: a byte list sits in memory from `address`
    within the domain `domain`. -/
@[hol "cakeml/misc/miscScript.sml" "bytes_in_memory_def" (words_as_type_indexed_bitvec)]
def bytesInMemoryHOL {width : Nat} [NeZero width] (address : BitVec width)
    (bytes : List (BitVec 8)) (memory : BitVec width → BitVec 8)
    (domain : BitVec width → Prop) : Prop :=
  match bytes with
  | [] => True
  | x :: xs => memory address = x ∧ domain address ∧
      bytesInMemoryHOL (address + 1) xs memory domain

/-- Wrapped address reassociation; Flapjack word arithmetic infrastructure. -/
private theorem advance {width : Nat} (a : BitVec width) (n : Nat) :
    (a + 1) + BitVec.ofNat width n = a + BitVec.ofNat width (n + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  exact congrArg (a + ·) (BitVec.add_comm _ _)
/-- Concatenation splits at the wrapped address after the prefix. -/
@[hol "cakeml/misc/miscScript.sml" "bytes_in_memory_APPEND" (words_as_type_indexed_bitvec)]
theorem bytesInMemory_append {width : Nat} [NeZero width]
    (l1 l2 : List (BitVec 8)) (pc : BitVec width)
    (mem : BitVec width → BitVec 8) (dm : BitVec width → Prop) :
    bytesInMemoryHOL pc (l1 ++ l2) mem dm ↔
      bytesInMemoryHOL pc l1 mem dm ∧
      bytesInMemoryHOL (pc + BitVec.ofNat width l1.length) l2 mem dm := by
  induction l1 generalizing pc with
  | nil => simp [bytesInMemoryHOL]
  | cons x xs ih =>
    simp only [List.cons_append, bytesInMemoryHOL, List.length_cons]
    rw [ih, advance]
    simp only [and_assoc]
/-- Memory agreement on every byte offset preserves the full byte region. -/
@[hol "cakeml/misc/miscScript.sml" "bytes_in_memory_change_mem" (words_as_type_indexed_bitvec)]
theorem bytesInMemory_changeMem {width : Nat} [NeZero width]
    (a : BitVec width) (bs : List (BitVec 8))
    (m1 m2 : BitVec width → BitVec 8) (md : BitVec width → Prop)
    (h : bytesInMemoryHOL a bs m1 md ∧
      ∀ n, n < bs.length → m1 (a + BitVec.ofNat width n) = m2 (a + BitVec.ofNat width n)) :
    bytesInMemoryHOL a bs m2 md := by
  induction bs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨⟨hx, hd, ht⟩, hm⟩
    have hz := hm 0 (by simp)
    simp at hz
    refine ⟨hz.symm.trans hx, hd, ih (a + 1) ⟨ht, ?_⟩⟩
    intro n hn
    rw [advance]
    exact hm (n + 1) (by simpa using Nat.succ_lt_succ hn)

/-- Original `bytes_in_memory_EL`: a byte in the region is the byte at its
    offset. -/
@[hol "cakeml/misc/miscScript.sml" "bytes_in_memory_EL" (words_as_type_indexed_bitvec)]
theorem bytesInMemory_EL {width : Nat} [NeZero width] (a : BitVec width)
    (bs : List (BitVec 8)) (m : BitVec width → BitVec 8) (md : BitVec width → Prop)
    (k : Nat) (h : bytesInMemoryHOL a bs m md ∧ k < bs.length) :
    m (a + BitVec.ofNat width k) = bs[k] := by
  revert a k
  induction bs with
  | nil =>
    intro a k h
    simp at h
  | cons x xs ih =>
    intro a k h
    obtain ⟨hb, hk⟩ := h
    simp only [bytesInMemoryHOL, List.length_cons] at hb hk
    rcases k with _ | j
    · simp [hb.1]
    · have hj : j < xs.length := by omega
      have hrec := ih (a + 1) j ⟨hb.2.2, hj⟩
      rw [advance] at hrec
      simpa using hrec

/-- Original `bytes_in_memory_change_domain`: if the domain contains every
address the byte list covers and grows to `md2` there, the byte-list-in-memory
property holds in `md2` too. HOL's `∈ md` is the predicate application. -/
@[hol "cakeml/misc/miscScript.sml" "bytes_in_memory_change_domain"
  (words_as_type_indexed_bitvec)]
theorem bytesInMemoryChangeDomain {width : Nat} [NeZero width] (a : BitVec width)
    (bs : List (BitVec 8)) (m : BitVec width → BitVec 8) (md1 md2 : BitVec width → Prop)
    (h : bytesInMemoryHOL a bs m md1 ∧
      ∀ n, n < bs.length ∧ md1 (a + BitVec.ofNat width n) →
        md2 (a + BitVec.ofNat width n)) :
    bytesInMemoryHOL a bs m md2 := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
      obtain ⟨hm, hd, htl⟩ := h.1
      refine ⟨hm, ?_, ?_⟩
      · simpa using h.2 0 ⟨by simp, by simpa using hd⟩
      · apply ih (a + 1) ?_
        constructor
        · exact htl
        · intro n hconj
          obtain ⟨hn, hmem⟩ := hconj
          rw [advance] at hmem ⊢
          exact h.2 (n + 1) ⟨by simp [hn], hmem⟩

end Flapjack
