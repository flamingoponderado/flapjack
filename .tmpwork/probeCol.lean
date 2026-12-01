import Flapjack.Basis.Pure.MlString.Order
import Flapjack.Basis.Pure.MlList.Collate

@[expose] public section

namespace Flapjack.Basis.Pure.MlString.Order

open Flapjack.Basis.Pure.MlString.MlString

private theorem collateAux_lt (f : HolChar → HolChar → Ordering) (s1 s2 : MlString) :
    ∀ (n len : Nat), n + len = strlen s1 → strlen s1 < strlen s2 →
      collateAux f s1 s2 .lt n len =
        Flapjack.Basis.Pure.MlList.collate f ((explode s1).drop n) ((explode s2).drop n) := by
  intro n len
  revert n
  induction len with
  | zero =>
    intro n hn hlt
    have hn' : n = strlen s1 := by omega
    subst n
    have hstr : strlen s1 = (explode s1).length := strlen_eq_explode_length s1
    have hstr2 : strlen s2 = (explode s2).length := strlen_eq_explode_length s2
    have h1 : (explode s1).drop (strlen s1) = [] :=
      List.drop_eq_nil_of_le (by rw [strlen_eq_explode_length]; omega)
    rw [collateAux, h1]
    have hne : (explode s2).drop (strlen s1) ≠ [] := by
      intro hnil
      rw [List.drop_eq_nil_iff] at hnil
      omega
    cases hdrop : (explode s2).drop (strlen s1) with
    | nil => exact absurd hdrop hne
    | cons h t => rfl
  | succ len ih =>
    intro n hn hlt
    have hnlt : n < strlen s1 := by omega
    have hn2 : n < strlen s2 := by omega
    have hnext : n + 1 + len = strlen s1 := by omega
    have hi1 : n < (explode s1).length := by
      rw [strlen_eq_explode_length] at hnlt
      exact hnlt
    have hi2 : n < (explode s2).length := by
      rw [strlen_eq_explode_length] at hn2
      exact hn2
    have hsub1 : strsub s1 n = (explode s1)[n] := holEl_eq_getElem n (explode s1) hi1
    have hsub2 : strsub s2 n = (explode s2)[n] := holEl_eq_getElem n (explode s2) hi2
    rw [collateAux, hsub1, hsub2, List.drop_eq_getElem_cons hi1, List.drop_eq_getElem_cons hi2]
    by_cases heq : f (explode s1)[n] (explode s2)[n] = .eq
    · rw [if_pos heq, ih (n + 1) hnext hlt, Flapjack.Basis.Pure.MlList.collate, if_pos heq]
    · rw [if_neg heq, Flapjack.Basis.Pure.MlList.collate, if_neg heq]

private theorem collateAux_eq (f : HolChar → HolChar → Ordering) (s1 s2 : MlString) :
    ∀ (n len : Nat), n + len = strlen s2 → strlen s1 = strlen s2 →
      collateAux f s1 s2 .eq n len =
        Flapjack.Basis.Pure.MlList.collate f ((explode s1).drop n) ((explode s2).drop n) := by
  intro n len
  revert n
  induction len with
  | zero =>
    intro n hn heq
    have hn' : n = strlen s2 := by omega
    subst n
    have hlen_eq : (explode s1).length = (explode s2).length := by
      rw [← strlen_eq_explode_length, ← strlen_eq_explode_length]
      exact heq
    have hstr2 : strlen s2 = (explode s2).length := strlen_eq_explode_length s2
    have h1 : (explode s1).drop (strlen s2) = [] :=
      List.drop_eq_nil_of_le (by rw [strlen_eq_explode_length]; omega)
    have h2 : (explode s2).drop (strlen s2) = [] :=
      List.drop_eq_nil_of_le (by rw [strlen_eq_explode_length]; omega)
    rw [collateAux, h1, h2]
    rfl
  | succ len ih =>
    intro n hn heq
    have hn2 : n < strlen s2 := by omega
    have hn1 : n < strlen s1 := by omega
    have hnext : n + 1 + len = strlen s2 := by omega
    have hi1 : n < (explode s1).length := by
      rw [strlen_eq_explode_length] at hn1
      exact hn1
    have hi2 : n < (explode s2).length := by
      rw [strlen_eq_explode_length] at hn2
      exact hn2
    have hsub1 : strsub s1 n = (explode s1)[n] := holEl_eq_getElem n (explode s1) hi1
    have hsub2 : strsub s2 n = (explode s2)[n] := holEl_eq_getElem n (explode s2) hi2
    rw [collateAux, hsub1, hsub2, List.drop_eq_getElem_cons hi1, List.drop_eq_getElem_cons hi2]
    by_cases hf : f (explode s1)[n] (explode s2)[n] = .eq
    · rw [if_pos hf, ih (n + 1) hnext heq, Flapjack.Basis.Pure.MlList.collate, if_pos hf]
    · rw [if_neg hf, Flapjack.Basis.Pure.MlList.collate, if_neg hf]

private theorem collateAux_gt (f : HolChar → HolChar → Ordering) (s1 s2 : MlString) :
    ∀ (n len : Nat), n + len = strlen s2 → strlen s2 < strlen s1 →
      collateAux f s1 s2 .gt n len =
        Flapjack.Basis.Pure.MlList.collate f ((explode s1).drop n) ((explode s2).drop n) := by
  intro n len
  revert n
  induction len with
  | zero =>
    intro n hn hlt
    have hn' : n = strlen s2 := by omega
    subst n
    have hstr : strlen s2 = (explode s2).length := strlen_eq_explode_length s2
    have hstr1 : strlen s1 = (explode s1).length := strlen_eq_explode_length s1
    have h2 : (explode s2).drop (strlen s2) = [] :=
      List.drop_eq_nil_of_le (by rw [strlen_eq_explode_length]; omega)
    rw [collateAux, h2]
    have hne : (explode s1).drop (strlen s2) ≠ [] := by
      intro hnil
      rw [List.drop_eq_nil_iff] at hnil
      omega
    cases hdrop : (explode s1).drop (strlen s2) with
    | nil => exact absurd hdrop hne
    | cons h t => rfl
  | succ len ih =>
    intro n hn hlt
    have hn2 : n < strlen s2 := by omega
    have hn1 : n < strlen s1 := by omega
    have hnext : n + 1 + len = strlen s2 := by omega
    have hi1 : n < (explode s1).length := by
      rw [strlen_eq_explode_length] at hn1
      exact hn1
    have hi2 : n < (explode s2).length := by
      rw [strlen_eq_explode_length] at hn2
      exact hn2
    have hsub1 : strsub s1 n = (explode s1)[n] := holEl_eq_getElem n (explode s1) hi1
    have hsub2 : strsub s2 n = (explode s2)[n] := holEl_eq_getElem n (explode s2) hi2
    rw [collateAux, hsub1, hsub2, List.drop_eq_getElem_cons hi1, List.drop_eq_getElem_cons hi2]
    by_cases hf : f (explode s1)[n] (explode s2)[n] = .eq
    · rw [if_pos hf, ih (n + 1) hnext hlt, Flapjack.Basis.Pure.MlList.collate, if_pos hf]
    · rw [if_neg hf, Flapjack.Basis.Pure.MlList.collate, if_neg hf]

theorem probe (f : HolChar → HolChar → Ordering) (s1 s2 : MlString) :
    collate f s1 s2 =
      Flapjack.Basis.Pure.MlList.collate f (explode s1) (explode s2) := by
  rw [collate]
  by_cases hlt : strlen s1 < strlen s2
  · rw [if_pos hlt, collateAux_lt f s1 s2 0 (strlen s1) (by omega) hlt]
    simp only [List.drop_zero]
  · rw [if_neg hlt]
    by_cases hgt : strlen s2 < strlen s1
    · rw [if_pos hgt, collateAux_gt f s1 s2 0 (strlen s2) (by omega) hgt]
      simp only [List.drop_zero]
    · rw [if_neg hgt, collateAux_eq f s1 s2 0 (strlen s2) (by omega) (by omega)]
      simp only [List.drop_zero]

end Flapjack.Basis.Pure.MlString.Order
