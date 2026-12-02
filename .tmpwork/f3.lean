import Flapjack.Basis.Pure.MlString.FieldsString

namespace Flapjack.Basis.Pure.MlString

open Flapjack

/-- Original `FIELDS_next`: a non-final field ends at a separator, and dropping
past it continues the split. -/
theorem fieldsHOL_next (ls l1 : List HolChar) (l2 : List (List HolChar))
    (P : HolChar → Bool) (hfields : fieldsHOL P ls = l1 :: l2)
    (hshort : l1.length < ls.length) :
    fieldsHOL P (ls.drop (l1.length + 1)) = l2 ∧
      ∃ c, l1 ++ [c] <+: ls ∧ P c = true := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    exact absurd hshort (by simp)
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hrt : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hpc : P h with
      | false =>
        rw [splitP, if_neg (by simp [hpc])] at hsplit
        simp at hsplit
      | true => rfl
    rw [hrt]
    constructor
    · simp [fieldsHOL]
    · exact ⟨h, by simp, hp⟩
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    rw [hjoin] at hshort
    simp at hshort
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    constructor
    · rw [hjoin, List.drop_append]
      have h1 : (a :: as).drop ((a :: as).length + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      have h2 : (a :: as).length + 1 - (a :: as).length = 1 := by omega
      rw [h1, h2]
      simp
    · refine ⟨b, ?_, hpb⟩
      rw [hjoin]
      simp

/-- Original `FIELDS_full`: a field as long as the whole string is the whole
string and the last field. -/
theorem fieldsHOL_full (P : HolChar → Bool) (ls l1 : List HolChar)
    (l2 : List (List HolChar)) (hfields : fieldsHOL P ls = l1 :: l2)
    (hlong : ls.length ≤ l1.length) : l1 = ls ∧ l2 = [] := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    obtain ⟨rfl, rfl⟩ := hfields
    exact ⟨rfl, rfl⟩
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    rw [List.length_nil] at hlong
    simp at hlong
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    exact ⟨hjoin.symm, rfl⟩
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    rw [hjoin, List.length_append, List.length_cons] at hlong
    omega


end Flapjack.Basis.Pure.MlStringnamespace Flapjack.Basis.Pure.MlString
/-- Original `FIELDS_next`: a non-final field ends at a separator, and dropping
past it continues the split. -/
theorem fieldsHOL_next (ls l1 : List HolChar) (l2 : List (List HolChar))
    (P : HolChar → Bool) (hfields : fieldsHOL P ls = l1 :: l2)
    (hshort : l1.length < ls.length) :
    fieldsHOL P (ls.drop (l1.length + 1)) = l2 ∧
      ∃ c, l1 ++ [c] <+: ls ∧ P c = true := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    exact absurd hshort (by simp)
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hrt : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hpc : P h with
      | false =>
        rw [splitP, if_neg (by simp [hpc])] at hsplit
        simp at hsplit
      | true => rfl
    rw [hrt]
    constructor
    · simp [fieldsHOL]
    · exact ⟨h, by simp, hp⟩
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    rw [hjoin] at hshort
    simp at hshort
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    constructor
    · rw [hjoin, List.drop_append]
      have h1 : (a :: as).drop ((a :: as).length + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      have h2 : (a :: as).length + 1 - (a :: as).length = 1 := by omega
      rw [h1, h2]
      simp
    · refine ⟨b, ?_, hpb⟩
      rw [hjoin]
      simp

/-- Original `FIELDS_full`: a field as long as the whole string is the whole
string and the last field. -/
theorem fieldsHOL_full (P : HolChar → Bool) (ls l1 : List HolChar)
    (l2 : List (List HolChar)) (hfields : fieldsHOL P ls = l1 :: l2)
    (hlong : ls.length ≤ l1.length) : l1 = ls ∧ l2 = [] := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    obtain ⟨rfl, rfl⟩ := hfields
    exact ⟨rfl, rfl⟩
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    rw [List.length_nil] at hlong
    simp at hlong
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    exact ⟨hjoin.symm, rfl⟩
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    rw [hjoin, List.length_append, List.length_cons] at hlong
    omega


end Flapjack.Basis.Pure.MlString

end Flapjack.Basis.Pure.MlString
