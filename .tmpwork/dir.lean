import Flapjack.Misc.Sptree.CopyShape
namespace Flapjack
private theorem sptMem_bn_left {α : Type} (l r : Spt α) (m : Nat) :
    sptMem (2 * m + 2) (.bn l r) ↔ sptMem m l := by
  rw [sptMem_bn]
  constructor
  · rintro (⟨m', hm', he⟩ | ⟨m', _, he⟩)
    · have : m' = m := by omega
      subst this; exact hm'
    · omega
  · intro hm
    exact Or.inl ⟨m, hm, rfl⟩
private theorem test {α β : Type} {x : α} {v : β} {l r : Spt β}
    (h : sptDomain (.ls x) = sptDomain (.bs l v r)) (m : Nat) :
    (2 * m + 2 = 0) ↔ sptMem m l := by
  have hp := (Iff.of_eq (congrFun h (2 * m + 2)))
  rw [sptMem_ls] at hp
  rw [show sptMem (2 * m + 2) (.bs l v r) ↔ sptMem m l from by
    rw [sptMem_bs]; constructor
    · rintro (h0 | ⟨m', hm', he⟩ | ⟨m', _, he⟩)
      · omega
      · have : m' = m := by omega
        subst this; exact hm'
      · omega
    · intro hm; exact Or.inr (Or.inl ⟨m, hm, rfl⟩)] at hp
  exact hp
end Flapjack
