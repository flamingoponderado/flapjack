import Flapjack.Basis.Pure.MlString.Split

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

noncomputable def tokensAltAux (f : HolChar → Bool) (s : MlString) (i j n : Nat) :
    List MlString :=
  if j < n then
    if f (strsub s j) then
      if i = j then tokensAltAux f s (i + 1) (j + 1) n
      else substring s i (j - i) :: tokensAltAux f s (j + 1) (j + 1) n
    else tokensAltAux f s i (j + 1) n
  else if i = j then [] else [substring s i (j - i)]
termination_by n - j
decreasing_by
  all_goals omega

private theorem substring_zero_len (s : MlString) (off : Nat) :
    substring s off 0 = .implode [] := by
  simp only [substring]
  split
  · simp
  · split
    · omega
    · simp

private theorem explode_substring_succ (s : MlString) (i j : Nat) (hij : i ≤ j)
    (hjn : j < strlen s) :
    explode (substring s i (j + 1 - i)) =
      explode (substring s i (j - i)) ++ [strsub s j] := by
  have hstep : j + 1 - i = (j - i) + 1 := by omega
  have hbound : i + (j - i) + 1 ≤ strlen s := by omega
  have hij' : i + (j - i) = j := by omega
  rw [hstep, substring_add s i (j - i) 1 hbound, hij', substring_one_strsub s j hjn]
  simp only [explode_strcat, explode_implode_eq, chrToStr]

private theorem acc_nil_iff (s : MlString) (i j : Nat) (hij : i ≤ j) (hjn : j ≤ strlen s) :
    (explode (substring s i (j - i))).reverse = [] ↔ i = j := by
  have hbound : i + (j - i) ≤ strlen s := by omega
  have hlen : strlen (substring s i (j - i)) = j - i := by
    rw [strlen_substring, if_pos hbound]
  constructor
  · intro h
    have h0 : (explode (substring s i (j - i))).length = 0 := by
      have := congrArg List.length h
      simpa using this
    rw [← strlen_eq_explode_length, hlen] at h0
    omega
  · intro h
    have h0 : j - i = 0 := by omega
    have hlen0 : (explode (substring s i (j - i))).length = 0 := by
      rw [← strlen_eq_explode_length, hlen, h0]
    have hnil : explode (substring s i (j - i)) = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil]
    rfl

private theorem singleton_eq_reverse_substring (s : MlString) (j : Nat) (hjn : j < strlen s) :
    [strsub s j] = (explode (substring s j (j + 1 - j))).reverse := by
  have h1 : j + 1 - j = 1 := by omega
  rw [h1, substring_one_strsub s j hjn]
  simp only [chrToStr, explode_implode_eq, List.reverse_singleton]

theorem probe (f : HolChar → Bool) (s : MlString) :
    ∀ (l : Nat) (acc : List HolChar) (j i : Nat), i ≤ j → j ≤ strlen s →
      strlen s - j = l → acc = (explode (substring s i (j - i))).reverse →
      tokensAux f s acc j l = tokensAltAux f s i j (strlen s) := by
  intro l
  induction l with
  | zero =>
      intro acc j i hij hjn hlen hacc
      have hjeq : j = strlen s := by omega
      subst j
      cases acc with
      | nil =>
          have hieq : i = strlen s :=
            (acc_nil_iff s i (strlen s) hij (by omega)).mp hacc.symm
          subst i
          rw [tokensAux, tokensAltAux.eq_def, if_neg (by omega : ¬ strlen s < strlen s)]
          rw [if_pos rfl]
      | cons h t =>
          have hhead : .implode (h :: t).reverse = substring s i (strlen s - i) := by
            rw [hacc, List.reverse_reverse, implode_explode]
          have hne : i ≠ strlen s := by
            intro heq
            have hnil : (explode (substring s i (strlen s - i))).reverse = [] :=
              (acc_nil_iff s i (strlen s) hij (by omega)).mpr heq
            rw [hnil] at hacc
            exact List.cons_ne_nil h t hacc
          rw [tokensAux, tokensAltAux.eq_def, if_neg (by omega : ¬ strlen s < strlen s)]
          rw [if_neg hne, hhead]
  | succ l ih =>
      intro acc j i hij hjn hlen hacc
      have hjn' : j < strlen s := by omega
      have hnext : strlen s - (j + 1) = l := by omega
      cases acc with
      | nil =>
          have hieq : i = j := (acc_nil_iff s i j hij hjn).mp hacc.symm
          subst i
          rw [tokensAux, tokensAltAux.eq_def, if_pos hjn']
          by_cases hf : f (strsub s j)
          · rw [if_pos hf, if_pos hf, if_pos rfl]
            refine ih [] (j + 1) (j + 1) (by omega) (by omega) hnext ?_
            rw [Nat.sub_self]
            simp only [substring_zero_len, explode_implode_eq, List.reverse_nil]
          · rw [if_neg hf, if_neg hf]
            refine ih [strsub s j] (j + 1) j (by omega) (by omega) hnext ?_
            exact singleton_eq_reverse_substring s j hjn'
      | cons h t =>
          have hne : i ≠ j := by
            intro heq
            have hnil : (explode (substring s i (j - i))).reverse = [] :=
              (acc_nil_iff s i j hij hjn).mpr heq
            rw [hnil] at hacc
            exact List.cons_ne_nil h t hacc
          rw [tokensAux, tokensAltAux.eq_def, if_pos hjn']
          by_cases hf : f (strsub s j)
          · rw [if_pos hf, if_pos hf, if_neg hne]
            have hhead : .implode (h :: t).reverse = substring s i (j - i) := by
              rw [hacc, List.reverse_reverse, implode_explode]
            have htail : tokensAux f s [] (j + 1) l =
                tokensAltAux f s (j + 1) (j + 1) (strlen s) := by
              refine ih [] (j + 1) (j + 1) (by omega) (by omega) hnext ?_
              rw [Nat.sub_self]
              simp only [substring_zero_len, explode_implode_eq, List.reverse_nil]
            rw [hhead, htail]
          · rw [if_neg hf, if_neg hf]
            have hacc' : strsub s j :: h :: t =
                (explode (substring s i (j + 1 - i))).reverse := by
              rw [hacc, explode_substring_succ s i j hij hjn', List.reverse_append]
              rw [List.reverse_singleton]
              rfl
            exact ih (strsub s j :: h :: t) (j + 1) i (by omega) (by omega) hnext hacc'

theorem probe2 (f : HolChar → Bool) (s : MlString) :
    tokens f s = tokensAltAux f s 0 0 (strlen s) := by
  rw [tokens]
  exact probe f s (strlen s) [] 0 0 (by omega) (by omega) (by omega) (by simp)

end Flapjack.Basis.Pure.MlString
