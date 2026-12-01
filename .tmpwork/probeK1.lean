import Flapjack.Misc.Sptree.Range
import Flapjack.Misc.Sptree.Map
import Flapjack.Misc.Sptree.Subspt
import Flapjack.Misc.SptreeLookup

@[expose] public section

namespace Flapjack

theorem rangeInsert2 {α : Type} (C : α) (n : Nat) (l : α) (fml : Spt α) :
    C ∈ sptRange (sptInsert n l fml) → C ∈ sptRange fml ∨ C = l := by
  intro h
  have hsub := rangeInsertSubset n l fml h
  rw [Set.mem_insert_iff] at hsub
  rcases hsub with heq | hmem
  · exact Or.inr heq
  · exact Or.inl hmem

theorem eqShapeMap {α β γ : Type} (t1 : Spt α) (t2 : Spt β) (f : α → γ) :
    sptEqShape (sptMap f t1) t2 = true ↔ sptEqShape t1 t2 = true := by
  induction t1 generalizing t2 with
  | ln =>
    cases t2 with
    | ln => rfl
    | ls _ => rfl
    | bn _ _ => rfl
    | bs _ _ _ => rfl
  | ls v =>
    cases t2 with
    | ln => rfl
    | ls _ => rfl
    | bn _ _ => rfl
    | bs _ _ _ => rfl
  | bn l r ihl ihr =>
    cases t2 with
    | ln => rfl
    | ls _ => rfl
    | bn l2 r2 => simp only [sptMap, sptEqShape, Bool.and_eq_true, ihl l2, ihr r2]
    | bs _ _ _ => rfl
  | bs l v r ihl ihr =>
    cases t2 with
    | ln => rfl
    | ls _ => rfl
    | bn _ _ => rfl
    | bs l2 _ r2 => simp only [sptMap, sptEqShape, Bool.and_eq_true, ihl l2, ihr r2]

theorem subsptDelete {α : Type} (a b : Spt α) (x : Nat) :
    sptSubspt a b → sptSubspt (sptDelete x a) b := by
  intro h k hk
  have hlk := (sptMem_iff_lookup k (sptDelete x a)).mp hk
  obtain ⟨v, hv⟩ := hlk
  have hkx : k ≠ x := by
    intro heq
    subst heq
    rw [sptLookup_sptDelete] at hv
    simp at hv
  have hsame : sptLookup k a = some v := by
    rw [sptLookup_sptDelete] at hv
    rw [if_neg hkx] at hv
    exact hv
  have hk' : sptMem k a := (sptMem_iff_lookup k a).mpr ⟨v, hsame⟩
  obtain ⟨hb, hlook⟩ := h k hk'
  exact ⟨hb, by rw [sptLookup_sptDelete, if_neg hkx]; exact hlook⟩

end Flapjack
