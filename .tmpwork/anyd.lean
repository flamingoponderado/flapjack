import Flapjack
open Flapjack.Compiler.Backend.ClosProps

namespace Flapjack.Compiler.Backend.ClosProps

private theorem union_ac {α : Type} (a b c d : Set α) :
    a ∪ b ∪ (c ∪ d) = a ∪ c ∪ (b ∪ d) := by
  simp only [Set.union_assoc]
  rw [Set.union_left_comm b c d]

theorem any_dests_call_dests_app_dests (xs : List ClosLang.Exp) :
    appCallDests none xs = appCallDests (some false) xs ∪ appCallDests (some true) xs := by
  induction xs using appCallDests.induct none with
  | case1 => simp [appCallDests]
  | case2 x y xs ih1 ih2 =>
    simp only [appCallDests]
    rw [ih1, ih2]
    exact union_ac _ _ _ _
  | case3 a a1 => simp [appCallDests]
  | case4 a a1 b c ih1 ih2 ih3 =>
    simp only [appCallDests]
    rw [ih1, ih2, ih3]
    simp only [Set.union_assoc, Set.union_left_comm]
  | case5 a xs body ih1 ih2 =>
    simp only [appCallDests]
    rw [ih1, ih2]
    exact union_ac _ _ _ _
  | case6 a body ih =>
    rw [appCallDests, appCallDests, appCallDests, ih]
  | case7 a body ih =>
    rw [appCallDests, appCallDests, appCallDests, ih]
  | case8 a a1 xs ih =>
    rw [appCallDests, appCallDests, appCallDests, ih]
  | case9 a loc fn args ih1 ih2 =>
    simp only [appCallDests]
    rw [ih1, ih2]
    simp only [Bool.false_eq_true, if_false]
    exact union_ac _ _ _ _
  | case10 a a1 a2 a3 body ih =>
    rw [appCallDests, appCallDests, appCallDests, ih]
  | case11 a a1 a2 functions body ih1 ih2 =>
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map] at ih1
    simp only [appCallDests]
    rw [ih1, ih2]
    exact union_ac _ _ _ _
  | case12 a a1 b ih1 ih2 =>
    simp only [appCallDests]
    rw [ih1, ih2]
    exact union_ac _ _ _ _
  | case13 a a1 dest args h ihrec => exact absurd h (by simp)
  | case14 a a1 dest args h ihrec =>
    rw [appCallDests, appCallDests, appCallDests]
    rw [if_neg h, if_pos rfl, if_neg (by simp), ihrec]
    simp only [Set.union_left_comm, Set.insert_eq]

end Flapjack.Compiler.Backend.ClosProps
