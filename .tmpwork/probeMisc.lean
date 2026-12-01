import Flapjack.Misc.List
import Flapjack.Misc.ListEl
import Flapjack.Misc.LastN
import Flapjack.Misc.Sorting
import Flapjack.Misc.StrongOrder
import Flapjack.Misc.PredSet
import Flapjack.Misc.Sptree
import Flapjack.Misc.Sptree.FromList.Domain
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2

@[expose] public section

namespace Flapjack

def genlist {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => genlist f n ++ [f n]

theorem genlist_range {α : Type} (f : Nat → α) (n : Nat) :
    genlist f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genlist, ih, List.range_succ, List.map_append]
    rfl

theorem genlistEqMap {α β : Type} [Nonempty β] (f : Nat → α) (n : Nat) (g : β → α)
    (ls : List β) :
    genlist f n = ls.map g ↔ ls.length = n ∧ ∀ m, m < n → f m = g (holEl m ls) := by
  rw [genlist_range]
  constructor
  · intro h
    have hlen : ls.length = n := by
      have hmap := congrArg List.length h
      simpa using hmap.symm
    refine ⟨hlen, ?_⟩
    intro m hm
    have hget : ((List.range n).map f)[m]? = (ls.map g)[m]? := congrArg (fun l => l[m]?) h
    simp only [List.getElem?_map] at hget
    have hbound : m < ls.length := by omega
    rw [List.getElem?_range hm, List.getElem?_eq_getElem hbound] at hget
    simp only [Option.map_some] at hget
    rw [holEl_eq_getElem m ls hbound]
    exact Option.some.inj hget
  · rintro ⟨hlen, hpt⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro m h1 h2
      have hm : m < n := by simpa using h1
      have hm2 : m < ls.length := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range (by simpa using hm)]
      rw [← holEl_eq_getElem m ls hm2]
      exact hpt m hm

theorem zipGenlist1 {α β : Type} [Nonempty α] (l : List α) (f : Nat → β) (n : Nat)
    (hlen : l.length = n) :
    List.zip (genlist f n) l = genlist (fun x => (f x, holEl x l)) n := by
  rw [← hlen, genlist_range, genlist_range]
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i h1 h2
    have hi : i < l.length := by
      have hlen' : i < (List.range l.length).length := by simpa using h2
      simpa using hlen'
    rw [List.getElem_zip, List.getElem_map, List.getElem_map, List.getElem_range (by simpa using hi)]
    rw [holEl_eq_getElem i l hi]

theorem listRelGenlistI {α : Type} [Nonempty α] (P : Nat → α → Prop) (xs : List α) :
    List.Forall₂ P (List.range xs.length) xs ↔ ∀ n, n < xs.length → P n (holEl n xs) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hlen, hall⟩ n hn
    rw [holEl_eq_getElem n xs hn]
    have h := hall n (by simpa using hn) hn
    rw [List.get_eq_getElem, List.getElem_range] at h
    exact h
  · intro hall
    refine ⟨by simp, ?_⟩
    intro i h1 h2
    have h := hall i h2
    rw [holEl_eq_getElem i xs h2] at h
    simpa only [List.get_eq_getElem, List.getElem_range] using h

theorem alookupGenlist {α : Type} (f : Nat → α) (n k : Nat) :
    List.lookup k ((List.range n).map (fun i => (i, f i))) = if k < n then some (f k) else none := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hsingle : List.lookup k [(n, f n)] =
        if (k == n) = true then some (f n) else none := by
      rw [List.lookup_cons, List.lookup_nil]
      cases hb : (k == n) with
      | true => simp
      | false => simp
    rw [List.range_succ, List.map_append, List.lookup_append, ih]
    simp only [List.map_cons, List.map_nil]
    rw [hsingle]
    by_cases hlt : k < n
    · rw [if_pos hlt]
      have hne : ¬ ((k == n) = true) := by
        rw [beq_iff_eq]
        omega
      rw [if_neg hne]
      simp only [Option.or]
      rw [if_pos (by omega)]
    · by_cases heq : k = n
      · subst heq
        rw [if_neg hlt]
        rw [if_pos (by simp)]
        simp only [Option.or]
        rw [if_pos (by omega)]
      · have hne : ¬ ((k == n) = true) := by
          rw [beq_iff_eq]
          exact heq
        rw [if_neg hlt, if_neg hne]
        simp only [Option.or]
        rw [if_neg (by omega)]

private theorem holLast_eq_getLast {α : Type} [Nonempty α] {l : List α} (h : l ≠ []) :
    holLast l = l.getLast h := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => simp [holLast, List.getLast]
    | cons y ys =>
      simp only [holLast]
      exact ih (by simp)

private theorem forall₂_append_singleton {α β : Type} (A : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β) (x : α) (y : β),
      List.Forall₂ A (l1 ++ [x]) (l2 ++ [y]) ↔ List.Forall₂ A l1 l2 ∧ A x y
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: l1, b :: l2, x, y => by
      simp only [List.cons_append, List.forall₂_cons]
      rw [forall₂_append_singleton A l1 l2 x y]
      simp only [and_assoc]

theorem listRelFrontLast {α β : Type} [Nonempty α] [Nonempty β] (A : α → β → Prop)
    (l1 : List α) (l2 : List β) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    List.Forall₂ A l1 l2 ↔
      List.Forall₂ A l1.dropLast l2.dropLast ∧ A (holLast l1) (holLast l2) := by
  conv_lhs => rw [← List.dropLast_append_getLast h1, ← List.dropLast_append_getLast h2]
  rw [forall₂_append_singleton, holLast_eq_getLast h1, holLast_eq_getLast h2]

theorem sortedInvImage_less_add (k : Nat) :
    holSorted (InvImage (· < ·) (fun x => k + x)) = holSorted (· < ·) := by
  funext l
  apply propext
  induction l with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact Iff.rfl
    | cons y rest =>
      simp only [holSorted, InvImage, Nat.add_lt_add_iff_left]
      rw [ih]

private theorem holSorted_append_greater {α : Type} (R : α → α → Prop) (x : α) :
    ∀ l : List α, holSorted R l → (∀ y, y ∈ l → R y x) → holSorted R (l ++ [x])
  | [], _, _ => trivial
  | [a], _, hx => by
      simp only [List.cons_append, List.nil_append, holSorted]
      exact ⟨hx a (by simp), trivial⟩
  | a :: b :: rest, hl, hx => by
      simp only [List.cons_append, holSorted] at hl ⊢
      exact ⟨hl.1,
        holSorted_append_greater R x (b :: rest) hl.2 (fun y hy => hx y (by simp [hy]))⟩

theorem sortedGenlistTimes (k n : Nat) (hk : 0 < k) :
    holSorted (· < ·) (genlist (fun x => x * k) n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact holSorted_append_greater (· < ·) (n * k) (genlist (fun x => x * k) n) ih (by
      intro y hy
      rw [genlist_range] at hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      rw [List.mem_range] at hi
      exact Nat.mul_lt_mul_of_pos_right hi hk)

theorem lastN_lemma {α : Type} (xs : List α) (x y : α) :
    wordSemLastN (xs.length + 1 + 1) (x :: y :: xs) = x :: y :: xs ∧
    wordSemLastN (xs.length + 1) (x :: xs) = x :: xs := by
  refine ⟨lastN_eq_self_of_length_le _ _ (by simp),
    lastN_eq_self_of_length_le _ _ (by simp)⟩

theorem lastN_tl {α : Type} (n : Nat) (x : α) (xs : List α) (h : n < xs.length) :
    wordSemLastN (n + 1) (x :: xs) = wordSemLastN (n + 1) xs := by
  unfold wordSemLastN
  rw [List.reverse_cons, List.take_append_of_le_length (by simp only [List.length_reverse]; omega)]

theorem lastN_alt {α : Type} (n : Nat) (x : α) (xs : List α) :
    wordSemLastN n ([] : List α) = [] ∧
    wordSemLastN n (x :: xs) = if (x :: xs).length ≤ n then x :: xs else wordSemLastN n xs := by
  constructor
  · simp [wordSemLastN]
  · by_cases h : (x :: xs).length ≤ n
    · rw [if_pos h]
      exact lastN_eq_self_of_length_le _ _ h
    · rw [if_neg h]
      unfold wordSemLastN
      rw [List.reverse_cons,
        List.take_append_of_le_length (by
          simp only [List.length_reverse] at ⊢
          simp only [List.length_cons] at h
          omega)]

theorem trichotomousInvImage {α β : Type} (R : α → α → Prop) (f : β → α) :
    holTrichotomous R ∧ holInj f (fun _ => True) (fun _ => True) →
      holTrichotomous (InvImage R f) := by
  rintro ⟨htri, hinj⟩ a b
  obtain ⟨_, hinj'⟩ := hinj
  rcases htri (f a) (f b) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hinj' a b ⟨trivial, trivial⟩ h))

theorem sum_range_double (n : Nat) : 2 * (List.range n).sum = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.mul_add, ih]
    have h : n * (n - 1) + 2 * n = (n + 1) * n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      have hn : n ≤ n * n := Nat.le_mul_self n
      omega
    rw [h]
    have h' : n + 1 - 1 = n := by omega
    rw [h']

theorem sum_range {n : Nat} : (List.range n).sum = n * (n - 1) / 2 := by
  have h := sum_range_double n
  omega

theorem forall₂_lookup_fromList {α : Type} (args : List α) :
    List.Forall₂ (fun v x => sptLookup v (sptFromList args) = some x)
      (List.range args.length) args := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, ?_⟩
  intro i h1 h2
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_range,
    sptLookupFromList_getElem?, List.getElem?_eq_getElem h2]

theorem forall₂_lookup_fromList_map {α β : Type} (f : α → β) (args : List α) :
    List.Forall₂ (fun v x => ∃ z, sptLookup v (sptFromList args) = some z ∧ x = f z)
      (List.range args.length) (args.map f) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, ?_⟩
  intro i h1 h2
  refine ⟨args[i]'(by simpa using h1), ?_, ?_⟩
  · rw [List.get_eq_getElem, List.getElem_range, sptLookupFromList_getElem?,
      List.getElem?_eq_getElem (by simpa using h1)]
  · rw [List.get_eq_getElem, List.getElem_map]

end Flapjack
