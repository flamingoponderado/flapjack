import Flapjack.Misc.Sptree
import Flapjack.Basis.Pure.MlString.Fields
import Flapjack.Basis.Pure.MlString.Length
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice

@[expose] public section

namespace Flapjack

open Flapjack.Basis.Pure.MlString Flapjack.Basis.Pure.MlString.MlString

def sptRange {α : Type} (tree : Spt α) : Set α := {v | ∃ n, sptLookup n tree = some v}

theorem rangeInsertSubset {α : Type} (n : Nat) (l : α) (fml : Spt α) :
    sptRange (sptInsert n l fml) ⊆ insert l (sptRange fml) := by
  intro w hw
  obtain ⟨m, hm⟩ := hw
  by_cases h : m = n
  · subst h
    rw [sptLookup_sptInsert_same] at hm
    rw [Set.mem_insert_iff]
    exact Or.inl (Option.some.inj hm.symm)
  · rw [sptLookup_sptInsert_ne n m l fml h] at hm
    exact Set.mem_insert_of_mem l ⟨m, hm⟩

theorem rangeInsert {α : Type} (n : Nat) (l : α) (fml : Spt α)
    (h : ¬ sptDomain fml n) : sptRange (sptInsert n l fml) = insert l (sptRange fml) := by
  apply Set.Subset.antisymm
  · exact rangeInsertSubset n l fml
  · intro w hw
    rw [Set.mem_insert_iff] at hw
    rcases hw with heq | hw
    · rw [heq]
      exact ⟨n, sptLookup_sptInsert_same n l fml⟩
    · obtain ⟨m, hm⟩ := hw
      have hne : m ≠ n := by
        intro heq
        apply h
        rw [← heq]
        exact (sptDomain_iff_lookup fml m).mpr ⟨w, hm⟩
      refine ⟨m, ?_⟩
      rw [sptLookup_sptInsert_ne n m l fml hne]
      exact hm

def sptEqShape {α β : Type} : Spt α → Spt β → Bool
  | .ln, .ln => true
  | .ls _, .ls _ => true
  | .bn l1 l2, .bn r1 r2 => sptEqShape l1 r1 && sptEqShape l2 r2
  | .bs l1 _ l2, .bs r1 _ r2 => sptEqShape l1 r1 && sptEqShape l2 r2
  | _, _ => false

noncomputable def splitlines (ls : MlString) : List MlString :=
  let lines := fields (fun c => c = BitVec.ofNat 8 10) ls
  if lines.getLast (fields_ne_nil (fun c => c = BitVec.ofNat 8 10) ls) = .implode [] then
    lines.dropLast
  else lines

end Flapjack
