import Flapjack.Basis.Pure.MlString.Split
import Flapjack.Misc.RichList

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

private theorem substring_zero_off (s : MlString) (len : Nat) :
    substring s 0 len = .implode ((explode s).take len) := by
  rw [substring, List.drop_zero]
  by_cases h : len ≤ strlen s
  · rw [if_pos (by simpa using h)]
  · rw [if_neg (by simpa using h)]
    have hle : strlen s ≤ len := by omega
    rw [if_pos (Nat.zero_le _)]
    rw [List.take_of_length_le (by simpa [strlen_eq_explode_length] using hle)]

private theorem substring_suffix (s : MlString) (i : Nat) :
    substring s i (strlen s - i) = .implode ((explode s).drop i) := by
  rw [substring]
  by_cases hi : i ≤ strlen s
  · rw [if_pos (by omega)]
    have hlen : ((explode s).drop i).length = strlen s - i := by
      rw [List.length_drop, strlen_eq_explode_length]
    rw [List.take_of_length_le (by omega)]
  · have hgt : strlen s < i := by omega
    rw [if_neg (by omega), if_neg (by omega)]
    rw [List.drop_eq_nil_of_le (by simpa [strlen_eq_explode_length] using (by omega : strlen s ≤ i))]

private theorem take_min (l : List HolChar) (n : Nat) :
    l.take (min l.length n) = l.take n := by
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_right h]
  · have hle : l.length ≤ n := by omega
    rw [Nat.min_eq_left hle, List.take_of_length_le hle, List.take_length]

private theorem extract_zero_some (s : MlString) (i : Nat) :
    extract s 0 (some i) = .implode ((explode s).take i) := by
  rw [extract]
  by_cases h : strlen s ≤ 0
  · rw [if_pos h]
    have h0 : (explode s).length = 0 := by
      simpa [strlen_eq_explode_length] using h
    have hnil : explode s = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil]
    simp
  · rw [if_neg h]
    rw [Nat.sub_zero, substring_zero_off, strlen_eq_explode_length, take_min]

private theorem extract_none (s : MlString) (i : Nat) :
    extract s i none = .implode ((explode s).drop i) := by
  rw [extract]
  by_cases h : strlen s ≤ i
  · rw [if_pos h]
    rw [List.drop_eq_nil_of_le (by simpa [strlen_eq_explode_length] using h)]
  · rw [if_neg h, substring_suffix]

theorem probe (P : HolChar → Bool) (s : MlString) (i : Nat) :
    splitlAux P s i =
      Prod.map (fun l => MlString.implode ((explode s).take i ++ l)) MlString.implode
        (splitP (fun c => !(P c)) ((explode s).drop i)) := by
  fun_induction splitlAux P s i with
  | case1 i hn ih1 =>
      rw [Bool.and_eq_true] at hn
      have hlt : i < strlen s := of_decide_eq_true hn.1
      have hp : P (strsub s i) = true := hn.2
      have hi : i < (explode s).length := by
        simpa [strlen_eq_explode_length] using hlt
      have hsub : strsub s i = (explode s)[i] := holEl_eq_getElem i (explode s) hi
      have hdrop : (explode s).drop i = strsub s i :: (explode s).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi, hsub]
      have htake : (explode s).take (i + 1) = (explode s).take i ++ [strsub s i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, hsub]
        rfl
      rw [ih1, hdrop, splitP, if_neg (by simp [hp]), htake]
      simp only [List.append_assoc]
      rfl
  | case2 i hn =>
      by_cases hlt : i < strlen s
      · have hp : ¬(P (strsub s i) = true) := by
          intro hpt
          apply hn
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true_eq.mpr hlt, hpt⟩
        have hi : i < (explode s).length := by
          simpa [strlen_eq_explode_length] using hlt
        have hsub : strsub s i = (explode s)[i] := holEl_eq_getElem i (explode s) hi
        have hdrop : (explode s).drop i = strsub s i :: (explode s).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi, hsub]
        rw [extract_zero_some, extract_none, hdrop, splitP, if_pos (by simp [hp])]
        simp
      · have hge : strlen s ≤ i := by omega
        rw [extract_zero_some, extract_none,
          List.drop_eq_nil_of_le (by simpa [strlen_eq_explode_length] using hge), splitP]
        simp

theorem probe2 (P : HolChar → Bool) (s : MlString) :
    splitl P s = Prod.map MlString.implode MlString.implode (splitL P (explode s)) := by
  rw [splitl, probe, splitL, List.drop_zero, List.take_zero]
  cases splitP (fun c => !(P c)) (explode s) with
  | mk a b => rfl

end Flapjack.Basis.Pure.MlString
