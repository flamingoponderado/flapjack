import Flapjack.Basis.Pure.MlString.Prefix

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

private theorem take_drop_split (l : List HolChar) (i k : Nat) :
    l.take i ++ (l.drop i).take k ++ l.drop (i + k) = l := by
  induction l generalizing i k with
  | nil => simp
  | cons h t ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.add_right_comm i 1 k]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [ih i k]

theorem probe (s1 s2 : MlString) :
    (isSubstring s1 s2 = true ↔ ∃ p s, s2 = strcat (strcat p s1) s) := by
  have h := isSubstring_SEG (explode s1) (explode s2)
  rw [implode_explode s1, implode_explode s2] at h
  constructor
  · intro hsub
    obtain ⟨i, hi, hseg⟩ := h.mp hsub
    have hlen1 : (explode s1).length ≤ ((explode s2).drop i).length := by
      rw [List.length_drop]
      omega
    refine ⟨.implode ((explode s2).take i),
      .implode ((explode s2).drop (i + (explode s1).length)), ?_⟩
    simp only [strcat_eq_implode_append, explode_implode, List.append_assoc]
    rw [← hseg, List.length_take, Nat.min_eq_left hlen1, ← List.append_assoc]
    rw [take_drop_split (explode s2) i (explode s1).length]
    exact (implode_explode s2).symm
  · rintro ⟨p, s, rfl⟩
    apply h.mpr
    refine ⟨(explode p).length, ?_, ?_⟩
    · rw [explode_strcat, explode_strcat, List.length_append, List.length_append]
      omega
    · have hlist : explode (strcat (strcat p s1) s) = explode p ++ (explode s1 ++ explode s) := by
        rw [explode_strcat, explode_strcat, List.append_assoc]
      rw [hlist, List.drop_append, List.drop_length, List.nil_append, Nat.sub_self,
        List.drop_zero, List.take_append, Nat.sub_self, List.take_zero, List.append_nil]
      rw [List.take_length]

end Flapjack.Basis.Pure.MlString
