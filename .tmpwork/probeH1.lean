import Flapjack.Misc.FindIndex
import Flapjack.Misc.RichList
import Flapjack.Misc.BasicFacts

@[expose] public section

namespace Flapjack

theorem splitList {α : Type} (xs : List α) :
    ∃ ys zs, xs = ys ++ zs ∧ xs.length / 2 = ys.length := by
  refine ⟨xs.take (xs.length / 2), xs.drop (xs.length / 2), ?_, ?_⟩
  · exact (List.take_append_drop (xs.length / 2) xs).symm
  · rw [List.length_take, Nat.min_eq_left]
    omega

theorem everyZipSplit {α β : Type} (l1 : List α) (l2 : List β) (P : α → Bool) (Q : β → Bool)
    (hlen : l1.length = l2.length) :
    (List.zip l1 l2).all (fun p => P p.1 && Q p.2) = true ↔
      l1.all P = true ∧ l2.all Q = true := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      rw [ih bs hlen]
      constructor
      · rintro ⟨⟨hpa, hqb⟩, hrest⟩
        exact ⟨⟨hpa, hrest.1⟩, ⟨hqb, hrest.2⟩⟩
      · rintro ⟨⟨hpa, hrest⟩, ⟨hqb, hrest2⟩⟩
        exact ⟨⟨hpa, hqb⟩, ⟨hrest, hrest2⟩⟩

theorem splitpTakeDrop {α : Type} [Nonempty α] (P : α → Bool) (i : Nat) (l : List α)
    (h1 : (l.take i).all (fun x => !(P x)) = true) (h2 : P (holEl i l) = true) :
    splitP P l = (l.take i, l.drop i) := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => simp [splitP]
    | succ k =>
      simp [splitP]
  | cons a as ih =>
    cases i with
    | zero =>
      have hpa : P a = true := by simpa only [holEl, holHd] using h2
      rw [splitP, if_pos hpa]
      simp
    | succ k =>
      have hpk : P a = false := by
        simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h1
        simpa using h1.1
      have h1' : (as.take k).all (fun x => !(P x)) = true := by
        simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h1
        exact h1.2
      have h2' : P (holEl k as) = true := by
        simpa only [holEl_cons_succ] using h2
      rw [splitP, if_neg (by simp [hpk]), ih k h1' h2']
      simp only [List.take_succ_cons, List.drop_succ_cons]

theorem fstSplitpDrop {α : Type} (P : α → Bool) (n : Nat) (l : List α)
    (h : (l.take n).all (fun x => !(P x)) = true) :
    (splitP P l).1 = l.take n ++ (splitP P (l.drop n)).1 := by
  induction n generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [splitP]
    | cons a as =>
      have hpa : P a = false := by
        simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
        simpa using h.1
      have h' : (as.take k).all (fun x => !(P x)) = true := by
        simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
        exact h.2
      rw [splitP, if_neg (by simp [hpa])]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [ih as h']

end Flapjack
