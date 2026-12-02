module

public import Flapjack.Misc.FindIndex.Distinct
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Flapjack.Misc

/-- Original `find_index_ALL_DISTINCT_REVERSE` (`cakeml/misc/miscScript.sml:1185`):
for a distinct list, searching the reverse from the same offset reports the
mirrored index. HOL's single conjunction premise stays one hypothesis; HOL's
total `EL` is only used in the proof and is read through the explicit bound, so
no inhabitancy instance is added to the statement. -/
@[hol "cakeml/misc/miscScript.sml" "find_index_ALL_DISTINCT_REVERSE"]
theorem findIndex_allDistinct_reverse {α : Type} [DecidableEq α]
    (ls : List α) (x : α) (m j : Nat)
    (h : ls.Nodup ∧ findIndex x ls m = some j) :
    findIndex x ls.reverse m = some (m + ls.length + m - j - 1) := by
  obtain ⟨hnodup, hfind⟩ := h
  have hmem : x ∈ ls := by
    by_contra hnot
    rw [findIndex_eq_none x ls m] at hnot
    rw [hnot] at hfind
    simp at hfind
  obtain ⟨i, hib, hxi⟩ := List.mem_iff_getElem.mp hmem
  have hforward : j = m + i := by
    have hstep := findIndex_nodup_getElem ls i m ⟨hnodup, hib⟩
    rw [hxi] at hstep
    rw [hstep] at hfind
    exact (Option.some.inj hfind).symm
  have hrevBound : ls.length - i - 1 < ls.reverse.length := by
    simp only [List.length_reverse]
    omega
  have hrevEl : ls.reverse[ls.length - i - 1] = x := by
    rw [← hxi]
    rw [List.getElem_reverse]
    congr 1
    omega
  have hrevFind := findIndex_nodup_getElem ls.reverse (ls.length - i - 1) m
    ⟨List.nodup_reverse.mpr hnodup, hrevBound⟩
  rw [hrevEl] at hrevFind
  rw [hrevFind]
  congr 1
  omega

end Flapjack.Misc
