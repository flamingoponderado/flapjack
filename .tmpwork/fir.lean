import Flapjack

namespace Flapjack.Misc

open Flapjack

theorem holEl_reverse_index {α : Type} [Nonempty α] (l : List α) (i : Nat)
    (hi : i < l.length) :
    holEl (l.length - i - 1) l.reverse = holEl i l := by
  rw [holEl_eq_getElem _ _ (by simp; omega), holEl_eq_getElem i l hi]
  rw [List.getElem_reverse]
  congr 1
  omega

theorem findIndex_allDistinct_reverse {α : Type} [DecidableEq α] [Nonempty α]
    (ls : List α) (x : α) (m j : Nat)
    (h : ls.Nodup ∧ findIndex x ls m = some j) :
    findIndex x ls.reverse m = some (m + ls.length + m - j - 1) := by
  obtain ⟨hnodup, hfind⟩ := h
  obtain ⟨i, hidx, hib, hval⟩ :=
    (findIndex_allDistinct_elEq ls hnodup x m j).mp hfind
  refine (findIndex_allDistinct_elEq ls.reverse (List.nodup_reverse.mpr hnodup) x m
    (m + ls.length + m - j - 1)).mpr
    ⟨ls.length - i - 1, by omega, by simp only [List.length_reverse]; omega, ?_⟩
  rw [hval, holEl_reverse_index ls i hib]

end Flapjack.Misc
