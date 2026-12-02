import Flapjack
open Flapjack.Basis.Pure.MlString

namespace Flapjack.Basis.Pure.MlString

theorem splitP_fst_not {α : Type} (P : α → Bool) :
    ∀ l : List α, ∀ c ∈ (splitP P l).1, P c = false := by
  intro l
  induction l with
  | nil =>
    intro c hc
    simp [splitP] at hc
  | cons h t ih =>
    intro c hc
    by_cases hp : P h = true
    · rw [splitP, if_pos hp] at hc
      simp at hc
    · have hpf : P h = false := by simpa using hp
      rw [splitP, if_neg hp] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hpf
      · exact ih c hc

theorem EVERY_TOKENS (P : HolChar → Bool) (ls : List HolChar) :
    ∀ l ∈ tokensHOL P ls, ∀ c ∈ l, P c = false := by
  induction ls using tokensHOL.induct P with
  | case1 =>
    intro l hl
    simp [tokensHOL] at hl
  | case2 h t r hsplit ih =>
    intro l hl
    rw [tokensHOL_split_nil P h t r hsplit] at hl
    exact ih l hl
  | case3 h t a as r hsplit ih =>
    intro l hl
    rw [tokensHOL_split_cons P h t a as r hsplit] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · have hnot := splitP_fst_not P (h :: t)
      rw [hsplit] at hnot
      exact hnot
    · exact ih l hl

theorem TOKENS_unchanged (P : HolChar → Bool) (ls : List HolChar)
    (h : ∀ c ∈ ls, P c = false) :
    tokensHOL P ls = if ls = [] then [] else [ls] := by
  cases ls with
  | nil => simp [tokensHOL]
  | cons hd tl =>
    have hany : (hd :: tl).any P = false := by
      cases hv : (hd :: tl).any P with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at hv
        obtain ⟨x, hx, hpx⟩ := hv
        rw [h x hx] at hpx
        simp at hpx
    have hsplit : splitP P (hd :: tl) = (hd :: tl, []) :=
      (splitP_eq_self_iff P (hd :: tl)).mpr hany
    rw [tokensHOL_split_cons P hd tl hd tl [] hsplit, tokensHOL_nil]
    simp

end Flapjack.Basis.Pure.MlString
