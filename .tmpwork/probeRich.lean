import Flapjack.Misc.RichList

@[expose] public section

namespace Flapjack

theorem append_typed {α : Type} (P : α → Bool) (l1 l2 : List α) :
    splitP P (l1 ++ l2) =
      if l1.any P then ((splitP P l1).1, (splitP P l1).2 ++ l2)
      else (l1 ++ (splitP P l2).1, (splitP P l2).2) := by
  induction l1 with
  | nil =>
    generalize h : splitP P l2 = p
    obtain ⟨a, b⟩ := p
    simp [h]
  | cons h t ih =>
    by_cases hp : P h
    · simp [splitP, hp]
    · have hpf : P h = false := by simpa using hp
      rw [List.cons_append, splitP, if_neg hp, splitP, if_neg hp,
        List.any_cons, hpf, Bool.false_or]
      by_cases ht : t.any P
      · rw [ih]
        simp only [if_pos ht]
      · rw [ih]
        simp only [if_neg ht]
        rfl

theorem snd_nil_typed {α : Type} (P : α → Bool) (ls r : List α) :
    splitP P ls = (r, []) ↔ r = ls ∧ ls.all (fun x => !(P x)) = true := by
  induction ls generalizing r with
  | nil => simp [splitP]
  | cons h t ih =>
    by_cases hp : P h
    · rw [splitP, if_pos hp, Prod.mk.injEq]
      constructor
      · intro h
        exact absurd h.2 (by simp)
      · rintro ⟨hr, hall⟩
        rw [List.all_cons, hp, Bool.not_true, Bool.false_and] at hall
        exact absurd hall (by simp)
    · have hpf : P h = false := by simpa using hp
      rw [splitP, if_neg hp, List.all_cons, hpf, Bool.not_false, Bool.true_and]
      constructor
      · intro hsplit
        rw [Prod.mk.injEq] at hsplit
        obtain ⟨hl, hr⟩ := hsplit
        have hall : t.all (fun x => !(P x)) = true :=
          (ih (splitP P t).1).mp (by rw [Prod.mk.injEq]; exact ⟨rfl, hr⟩) |>.2
        have hsplit_t : splitP P t = (t, []) := (ih t).mpr ⟨rfl, hall⟩
        have hft : (splitP P t).1 = t := by rw [hsplit_t]
        exact ⟨by rw [← hl, hft], hall⟩
      · rintro ⟨hr, hall⟩
        have hsplit_t : splitP P t = (t, []) := (ih t).mpr ⟨rfl, hall⟩
        rw [Prod.mk.injEq]
        exact ⟨by rw [hr, hsplit_t], by rw [hsplit_t]⟩

end Flapjack
