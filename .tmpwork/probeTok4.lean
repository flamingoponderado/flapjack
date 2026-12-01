import Flapjack.Basis.Pure.MlString.Split
import Flapjack.Misc.RichList

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

noncomputable def tokensHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => []
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => tokensHOL P r.tail
    | (a :: as, r) => (a :: as) :: tokensHOL P r
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]
    simp
  · have hjoin : h :: t = (a :: as) ++ r := splitP_join P (h :: t) (a :: as) r _hsplit
    rw [hjoin]
    simp only [List.length_cons, List.length_append]
    omega

private theorem tokensHOL_nil (P : HolChar → Bool) : tokensHOL P [] = [] := by
  rw [tokensHOL]

private theorem tokensHOL_split_nil (P : HolChar → Bool) (h : HolChar) (t r : List HolChar)
    (hsp : splitP P (h :: t) = ([], r)) :
    tokensHOL P (h :: t) = tokensHOL P r.tail := by
  rw [tokensHOL, hsp]

private theorem tokensHOL_split_cons (P : HolChar → Bool) (h : HolChar) (t : List HolChar)
    (a : HolChar) (as r : List HolChar) (hsp : splitP P (h :: t) = (a :: as, r)) :
    tokensHOL P (h :: t) = (a :: as) :: tokensHOL P r := by
  rw [tokensHOL, hsp]

theorem probe (P : HolChar → Bool) (l1 : List HolChar) (x : HolChar) (l2 : List HolChar)
    (hx : P x = true) :
    tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2 := by
  have key : ∀ (n : Nat), ∀ (l1 : List HolChar), l1.length ≤ n →
      ∀ (x : HolChar) (l2 : List HolChar), P x = true →
        tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2 := by
    intro n
    induction n with
    | zero =>
      intro l1 hlen x l2 hx
      have hnil : l1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil, List.nil_append]
      rw [tokensHOL_split_nil P x l2 (x :: l2) (by rw [splitP, if_pos hx])]
      rw [List.tail_cons, tokensHOL_nil]
      rfl
    | succ n ih =>
      intro l1 hlen x l2 hx
      cases l1 with
      | nil =>
        rw [List.nil_append]
        rw [tokensHOL_split_nil P x l2 (x :: l2) (by rw [splitP, if_pos hx])]
        rw [List.tail_cons, tokensHOL_nil]
        rfl
      | cons h t =>
        have hlen_t : t.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        rw [List.cons_append]
        by_cases hp : P h = true
        · have hsp1 : splitP P (h :: t) = ([], h :: t) := by rw [splitP, if_pos hp]
          have hsp2 : splitP P (h :: (t ++ x :: l2)) = ([], h :: (t ++ x :: l2)) := by
            rw [splitP, if_pos hp]
          rw [tokensHOL_split_nil P h t (h :: t) hsp1,
            tokensHOL_split_nil P h (t ++ x :: l2) (h :: (t ++ x :: l2)) hsp2]
          simp only [List.tail_cons]
          rw [ih t hlen_t x l2 hx]
        · have hsp1 : splitP P (h :: t) = (h :: (splitP P t).1, (splitP P t).2) := by
            rw [splitP, if_neg hp]
          have hsp2 : splitP P (h :: (t ++ x :: l2)) =
              (h :: (splitP P (t ++ x :: l2)).1, (splitP P (t ++ x :: l2)).2) := by
            rw [splitP, if_neg hp]
          rw [tokensHOL_split_cons P h t h (splitP P t).1 (splitP P t).2 hsp1,
            tokensHOL_split_cons P h (t ++ x :: l2) h (splitP P (t ++ x :: l2)).1
              (splitP P (t ++ x :: l2)).2 hsp2]
          have hlen_s : (splitP P t).2.length ≤ n := by
            have hjoin : t = (splitP P t).1 ++ (splitP P t).2 :=
              splitP_join P t (splitP P t).1 (splitP P t).2 rfl
            rw [hjoin] at hlen_t
            simp only [List.length_append] at hlen_t
            omega
          by_cases ht : t.any P
          · rw [splitP_append P t (x :: l2), if_pos ht]
            rw [ih (splitP P t).2 hlen_s x l2 hx]
            rw [List.cons_append]
          · rw [splitP_append P t (x :: l2), if_neg ht]
            have hany : splitP P (x :: l2) = ([], x :: l2) := by rw [splitP, if_pos hx]
            rw [hany]
            have hall : t.all (fun c => !(P c)) = true := by
              rw [List.all_eq_true]
              intro c hc
              by_cases hc' : P c = true
              · exact absurd ((List.any_eq_true).mpr ⟨c, hc, hc'⟩) ht
              · simpa using hc'
            have hsp_t : splitP P t = (t, []) := (splitP_snd_nil_iff P t t).mpr ⟨rfl, hall⟩
            rw [hsp_t]
            rw [tokensHOL_split_nil P x l2 (x :: l2) hany]
            simp only [List.tail_cons, tokensHOL_nil, List.nil_append, List.cons_append]
            rw [List.append_nil]
  exact key l1.length l1 (by omega) x l2 hx

end Flapjack.Basis.Pure.MlString
