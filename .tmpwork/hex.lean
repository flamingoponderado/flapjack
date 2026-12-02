import Flapjack.Misc.NumToHexString
import Flapjack.Misc.Numposrep
import Mathlib.Tactic
open Flapjack
open Flapjack.Basis.Pure.MlString

namespace Flapjack

private theorem holL2n_append_zero (b : Nat) (xs : List Nat) :
    holL2n b (xs ++ [0]) = holL2n b xs := by
  induction xs with
  | nil => simp [holL2n]
  | cons x xs ih => simp [holL2n, ih]

private theorem holUnhex_lt_sixteen (c : HolChar) : holUnhex c < 16 := by
  rw [holUnhex]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · omega

theorem numFromHexString_length_2_test (d1 d2 : HolChar) :
    holNumFromHexString [d1, d2] < 256 := by
  have h1 := holUnhex_lt_sixteen d1
  have h2 := holUnhex_lt_sixteen d2
  simp only [holNumFromHexString, holS2n]
  simp only [List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    List.nil_append, List.singleton_append]
  simp only [holL2n]
  omega

theorem numFromHexString_leading_0_test (ls : List HolChar) (_h : ls ≠ []) :
    holNumFromHexString ((48 : BitVec 8) :: ls) = holNumFromHexString ls := by
  have h0 : holUnhex (48 : BitVec 8) = 0 := by simp [holUnhex]
  simp only [holNumFromHexString, holS2n]
  rw [List.reverse_cons]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [h0, holL2n_append_zero]

end Flapjack
