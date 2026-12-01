module

public import Flapjack.Misc.Sptree.ToAList
public import Flapjack.Misc.AsmWriteBytearray
public import Flapjack.Misc.Words.AllWords
public import Mathlib.Tactic

@[expose] public section

namespace Flapjack

example {α : Type} (a b : Spt α)
    (h : sptDifference a b = .ln ∧ sptSubspt b a) :
    sptDomain a = sptDomain b := by
  obtain ⟨hdiff, hsub⟩ := h
  funext k
  show sptMem k a = sptMem k b
  apply propext
  have hlk : (if sptLookup k b = none then sptLookup k a else none) = none := by
    rw [← sptLookupDifference a b k]
    rw [hdiff]
    rfl
  constructor
  · intro ha
    cases hb : sptLookup k b with
    | none =>
        rw [hb] at hlk
        simp at hlk
        unfold sptMem sptDomain at ha
        rw [hlk] at ha
        simp at ha
    | some v =>
        unfold sptMem sptDomain
        rw [hb]
        rfl
  · intro hb
    exact (hsub k hb).1

open Flapjack.Misc.Words in
example {width : Nat} [NeZero width] (a : BitVec width) (bs : List (BitVec 8))
    (m : BitVec width → BitVec 8) (z : BitVec 8) (x : BitVec width)
    (h : ¬ x ∈ allWords a bs.length ∧ z = m x) :
    asmWriteBytearrayHOL a bs m x = z := by
  induction bs generalizing a with
  | nil =>
      obtain ⟨hnotin, hz⟩ := h
      simp only [asmWriteBytearrayHOL]
      exact hz.symm
  | cons b rest ih =>
      obtain ⟨hnotin, hz⟩ := h
      have hne : x ≠ a := by
        intro hx
        apply hnotin
        rw [List.length_cons, hx]
        simp only [allWords]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      have hnotin' : ¬ x ∈ allWords (a + 1) rest.length := by
        intro hmem
        apply hnotin
        rw [List.length_cons]
        simp only [allWords]
        exact Set.mem_insert_iff.mpr (Or.inr hmem)
      simp only [asmWriteBytearrayHOL, if_neg hne]
      exact ih (a + 1) ⟨hnotin', hz⟩
