import Flapjack.Basis.Pure.MlString.Fields

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

noncomputable def fieldsAltAux (f : HolChar → Bool) (s : MlString) (i j n : Nat) :
    List MlString :=
  if j < n then
    if f (strsub s j) then
      substring s i (j - i) :: fieldsAltAux f s (j + 1) (j + 1) n
    else fieldsAltAux f s i (j + 1) n
  else [substring s i (j - i)]
termination_by n - j
decreasing_by
  all_goals omega

private theorem substring_zero_len (s : MlString) (off : Nat) : substring s off 0 = .implode [] := by
  simp only [substring]
  split
  · simp
  · split
    · omega
    · simp

private theorem explode_substring_succ (s : MlString) (i j : Nat) (hij : i ≤ j)
    (hjn : j < strlen s) :
    explode (substring s i (j + 1 - i)) = explode (substring s i (j - i)) ++ [strsub s j] := by
  have hstep : j + 1 - i = (j - i) + 1 := by omega
  have hbound : i + (j - i) + 1 ≤ strlen s := by omega
  have hij' : i + (j - i) = j := by omega
  rw [hstep, substring_add s i (j - i) 1 hbound, hij', substring_one_strsub s j hjn]
  simp only [explode_strcat, explode_implode_eq, chrToStr]

theorem probe (f : HolChar → Bool) (s : MlString) :
    ∀ (l : Nat) (acc : List HolChar) (j i : Nat), i ≤ j → j ≤ strlen s →
      strlen s - j = l → acc = (explode (substring s i (j - i))).reverse →
      fieldsAux f s acc j l = fieldsAltAux f s i j (strlen s) := by
  intro l
  induction l with
  | zero =>
      intro acc j i hij hjn hlen hacc
      have hjeq : j = strlen s := by omega
      subst j
      rw [fieldsAux, fieldsAltAux.eq_def, if_neg (by omega : ¬ strlen s < strlen s)]
      rw [hacc, List.reverse_reverse, implode_explode]
  | succ l ih =>
      intro acc j i hij hjn hlen hacc
      have hjn' : j < strlen s := by omega
      have hnext : strlen s - (j + 1) = l := by omega
      rw [fieldsAux, fieldsAltAux.eq_def, if_pos hjn']
      by_cases hf : f (strsub s j)
      · rw [if_pos hf, if_pos hf]
        have hhead : .implode acc.reverse = substring s i (j - i) := by
          rw [hacc, List.reverse_reverse, implode_explode]
        have htail : fieldsAux f s [] (j + 1) l = fieldsAltAux f s (j + 1) (j + 1) (strlen s) := by
          refine ih [] (j + 1) (j + 1) (by omega) (by omega) hnext ?_
          rw [Nat.sub_self]
          simp only [substring_zero_len, explode_implode_eq, List.reverse_nil]
        rw [hhead, htail]
      · rw [if_neg hf, if_neg hf]
        have hacc' : strsub s j :: acc = (explode (substring s i (j + 1 - i))).reverse := by
          rw [hacc, explode_substring_succ s i j hij hjn', List.reverse_append]
          rw [List.reverse_singleton]
          rfl
        exact ih (strsub s j :: acc) (j + 1) i (by omega) (by omega) hnext hacc'

end Flapjack.Basis.Pure.MlString
