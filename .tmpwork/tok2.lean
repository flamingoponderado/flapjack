import Flapjack
open Flapjack.Basis.Pure.MlString

namespace Flapjack.Basis.Pure.MlString

theorem TOKENS_FLAT_MAP_SNOC (x : HolChar) (ls : List (List HolChar))
    (h : (∀ l ∈ ls, ∀ c ∈ l, x ≠ c) ∧ (∀ l ∈ ls, l ≠ [])) :
    tokensHOL (fun c => x == c) (List.flatten (ls.map (fun l => l ++ [x]))) = ls := by
  obtain ⟨hnx, hnn⟩ := h
  induction ls with
  | nil => simp [tokensHOL]
  | cons hd tl ih =>
    have hhd : hd ≠ [] := hnn hd (by simp)
    have hx : (fun c => x == c) x = true := by simp
    have hmem : ∀ c ∈ hd, (fun c => x == c) c = false := by
      intro c hc
      have hne := hnx hd (by simp) c hc
      simp [hne]
    have hsplit : tokensHOL (fun c => x == c) hd = [hd] := by
      rw [tokensHOL_unchanged _ hd hmem]
      simp [hhd]
    have ih' : tokensHOL (fun c => x == c)
        (List.flatten (List.map (fun l => l ++ [x]) tl)) = tl :=
      ih (fun l hl => hnx l (by simp [hl])) (fun l hl => hnn l (by simp [hl]))
    simp only [List.map_cons, List.flatten_cons]
    rw [show hd ++ [x] ++ (List.map (fun l => l ++ [x]) tl).flatten
        = hd ++ x :: (List.map (fun l => l ++ [x]) tl).flatten by simp]
    rw [tokensHOL_append (fun c => x == c) hd x _ hx, hsplit, ih']
    simp

end Flapjack.Basis.Pure.MlString
