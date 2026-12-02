module

public import Flapjack.Misc.BytesInMemory
public import Flapjack.Misc.Words.ReadBytearrayAllWords

@[expose] public section

/-!
# asmProps `read_bytearray_IMP_bytes_in_memory`

Counterpart of `cakeml/compiler/encoders/asm/asmPropsScript.sml`'s
`read_bytearray_IMP_bytes_in_memory`.  A successful `read_bytearray` read places
the returned byte list in memory, provided the source memory `m` holds exactly
the bytes `m'` yields on every consulted word and `md` covers those words.

`read_bytearray` is the reviewed `readBytearrayGenericHOL` reader (it recurses on
the length, not on the list), and `bytes_in_memory` is the reviewed
`bytesInMemoryHOL` predicate, so the induction is on the length with the byte
list reverted, matching HOL's `Induct_on ba` combined with the `LENGTH` premise.
-/

namespace Flapjack
open Flapjack.Misc.Words

/-- One step of the reader: a non-empty read is a head byte plus a shorter read
    from the next address. -/
private theorem readBytearrayGenericHOL_cons {width : Nat} [NeZero width] {α : Type}
    (p : BitVec width) (n : Nat) (m : BitVec width → Option α) (a : α) (as : List α) :
    readBytearrayGenericHOL p (n + 1) m = some (a :: as) ↔
      m p = some a ∧ readBytearrayGenericHOL (p + 1) n m = some as := by
  simp only [readBytearrayGenericHOL]
  cases hm : m p with
  | none => simp
  | some b =>
    cases hr : readBytearrayGenericHOL (p + 1) n m with
    | none => simp
    | some bs => simp [Option.some.injEq, List.cons.injEq]

/-- Original `read_bytearray_IMP_bytes_in_memory`: if `n` is the length of `ba`,
every word in `all_words p n` is in `md` and `m` agrees with `m'` there, and the
reader returns `ba`, then `ba` sits in `m'` from `p` within `md`. -/
@[hol "cakeml/compiler/encoders/asm/asmPropsScript.sml"
  "read_bytearray_IMP_bytes_in_memory" (words_as_type_indexed_bitvec)]
theorem readBytearrayImpBytesInMemory {width : Nat} [NeZero width] (p : BitVec width)
    (n : Nat) (m : BitVec width → Option (BitVec 8)) (ba : List (BitVec 8))
    (m' : BitVec width → BitVec 8) (md : BitVec width → Prop)
    (h : n = ba.length ∧
      (∀ k, k ∈ allWords p n → (md k ∧ m k = some (m' k))) ∧
      readBytearrayGenericHOL p n m = some ba) :
    bytesInMemoryHOL p ba m' md := by
  have gen : ∀ (n : Nat) (ba : List (BitVec 8)) (p : BitVec width)
      (m : BitVec width → Option (BitVec 8)) (m' : BitVec width → BitVec 8)
      (md : BitVec width → Prop),
      n = ba.length ∧
        (∀ k, k ∈ allWords p n → (md k ∧ m k = some (m' k))) ∧
        readBytearrayGenericHOL p n m = some ba →
      bytesInMemoryHOL p ba m' md := by
    intro n
    induction n with
    | zero =>
      intro ba p m m' md h
      cases ba with
      | nil => simp [bytesInMemoryHOL]
      | cons b bs => simp at h
    | succ j ih =>
      intro ba p m m' md h
      obtain ⟨hlen, hdom, hread⟩ := h
      cases ba with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons] at hlen
        have hlen' : j = bs.length := by omega
        obtain ⟨hbv, hrest⟩ :=
          (readBytearrayGenericHOL_cons (α := BitVec 8) p j m b bs).mp hread
        have hp : p ∈ allWords p (j + 1) := by
          simp only [allWords]
          exact Or.inl rfl
        obtain ⟨hdp, hmp⟩ := hdom p hp
        rw [hbv] at hmp
        simp only [Option.some.injEq] at hmp
        have hsub : ∀ k, k ∈ allWords (p + 1) j → (md k ∧ m k = some (m' k)) := by
          intro k hk
          apply hdom k
          simp only [allWords]
          exact Or.inr hk
        simp only [bytesInMemoryHOL]
        exact ⟨hmp.symm, hdp, ih bs (p + 1) m m' md ⟨hlen', hsub, hrest⟩⟩
  exact gen n ba p m m' md h
