import Flapjack.Misc.BasicFacts
import Flapjack.Misc.UpdateList
import Flapjack.Misc.OptionLeast
import Flapjack.Misc.Bit
import Flapjack.Misc.PredSet
import Flapjack.Misc.RichList
import Flapjack.Basis.Pure.MlString.Fields
import Flapjack.Basis.Pure.MlString.Length
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Induction
import Mathlib.Data.Set.Lattice

@[expose] public section

namespace Flapjack

open Flapjack.Misc.UpdateList
open Flapjack.Basis.Pure.MlString
open Flapjack.Basis.Pure.MlString.MlString

theorem insertAtI_app {α : Type} (n : Nat) (l c1 c2 : List α)
    (h : n + c1.length + c2.length ≤ l.length) :
    insertAtI (c1 ++ c2) n l = insertAtI c1 n (insertAtI c2 (n + c1.length) l) := by
  have htake : (l.take (n + c1.length) ++ c2 ++ l.drop (n + c1.length + c2.length)).take n
      = l.take n := by
    rw [List.take_append_of_le_length (by
      simp only [List.length_take, List.length_append]
      omega)]
    rw [List.take_append_of_le_length (by
      simp only [List.length_take]
      omega)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hdrop : (l.take (n + c1.length) ++ c2 ++ l.drop (n + c1.length + c2.length)).drop
        (n + c1.length)
      = c2 ++ l.drop (n + c1.length + c2.length) := by
    rw [List.drop_append_of_le_length (by
      simp only [List.length_take, List.length_append]
      omega)]
    rw [List.drop_append_of_le_length (by
      simp only [List.length_take]
      omega)]
    rw [List.drop_eq_nil_of_le (by
      simp only [List.length_take]
      omega)]
    rw [List.nil_append]
  unfold insertAtI
  rw [htake, hdrop]
  simp only [List.length_append, Nat.add_assoc, List.append_assoc]

theorem splitPConsImp {α : Type} (P : α → Bool) (ls l' r : List α)
    (h : splitP P ls = (l', r)) (hr : r ≠ []) : ls.any P := by
  induction ls generalizing l' r with
  | nil =>
    simp [splitP] at h
    exact absurd h.2 hr
  | cons hd tl ih =>
    cases hp : P hd with
    | true =>
      rw [splitP, hp] at h
      simp only at h
      rw [List.any_cons, hp]
      rfl
    | false =>
      rw [splitP, hp] at h
      obtain ⟨-, rfl⟩ := h
      rw [List.any_cons, hp]
      exact ih _ _ rfl hr

theorem splitPSndDrop {α : Type} (P : α → Bool) (n : Nat) (l : List α)
    (h : (l.take n).all (fun x => ! P x) = true) :
    (splitP P (l.drop n)).2 = (splitP P l).2 := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [splitP]
    | cons hd tl =>
      rw [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hhd, htl⟩ := h
      have hfalse : P hd = false := by
        cases hp : P hd with
        | true => rw [hp] at hhd
                  simp at hhd
        | false => rfl
      rw [List.drop_succ_cons, splitP, hfalse]
      exact ih tl htl

private theorem holLast_append_of_ne_nil {α : Type} [Nonempty α] (a b : List α) (h : b ≠ []) :
    holLast (a ++ b) = holLast b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, holLast_cons, if_neg]
    · exact ih
    · intro heq
      rw [List.append_eq_nil_iff] at heq
      exact h heq.2

private theorem flatten_eq_nil_of_all_nil {α : Type} :
    ∀ ls : List (List α), (∀ a, a ∈ ls → a = []) → ls.flatten = [] := by
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons hd tl ih =>
    intro hall
    rw [List.flatten_cons, hall hd (by simp), ih (fun a ha => hall a (by simp [ha]))]
    simp

private theorem flatten_ne_nil_filter {α : Type} {ls : List (List α)}
    (h : ls.flatten ≠ []) : ls.filter (fun l => l ≠ []) ≠ [] := by
  intro hf
  apply h
  apply flatten_eq_nil_of_all_nil
  rw [List.filter_eq_nil_iff] at hf
  intro a ha
  by_cases h' : a = []
  · exact h'
  · have hcontra := hf a ha
    simp [h'] at hcontra

theorem lastFlat {α : Type} [Nonempty α] (ls : List (List α))
    (h : List.flatten ls ≠ []) :
    holLast (List.flatten ls) = holLast (holLast (ls.filter (fun l => l ≠ []))) := by
  induction ls using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ls x ih =>
    rw [List.flatten_append, List.flatten_singleton, List.filter_append]
    by_cases hx : x = []
    · subst hx
      have hfl : ls.flatten ≠ [] := by
        intro hnil
        apply h
        rw [List.flatten_append, List.flatten_singleton, hnil]
        simp
      simp only [List.filter_cons, List.filter_nil]
      simp
      simpa using ih hfl
    · have hsingle : List.filter (fun l => l ≠ []) [x] = [x] := by
        simp [hx]
      rw [hsingle]
      have hne : ([x] : List (List α)) ≠ [] := by simp
      have hxne : x ≠ [] := hx
      rw [holLast_append_of_ne_nil ls.flatten x hxne]
      rw [holLast_append_of_ne_nil (List.filter (fun l => l ≠ []) ls) [x] hne]
      simp only [holLast]

theorem updateListNotMem {α β : Type} [DecidableEq α] (ls : List (α × β)) :
    ∀ (f : α → β) (x : α), x ∉ ls.map Prod.fst → updateList f ls x = f x := by
  induction ls with
  | nil => intro f x _; rfl
  | cons hd tl ih =>
    intro f x h
    rw [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨hne, htl⟩ := h
    have hstep : updateList f (hd :: tl) =
        updateList (fun y => if hd.1 = y then hd.2 else f y) tl := rfl
    rw [hstep, ih _ x htl]
    rw [if_neg (by
      intro heq
      exact hne heq.symm)]

theorem oleastSomeImp (P : Nat → Prop) (i : Nat) (h : holOLeast P = some i) :
    P i ∧ ∀ n, n < i → ¬ P n := by
  classical
  unfold holOLeast at h
  split at h
  · rename_i hex
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
  · simp at h

theorem log2Times2 (n : Nat) (h : 0 < n) :
    holLOG2 (2 * n) = holLOG2 n + 1 := by
  rw [holLOG2_eq_log2 (by omega), holLOG2_eq_log2 h, Nat.log2_two_mul (by omega)]

theorem mapChrW2n11 (ws1 ws2 : List (BitVec 8)) :
    ws1.map (fun w => BitVec.ofNat 8 (BitVec.toNat w)) =
      ws2.map (fun w => BitVec.ofNat 8 (BitVec.toNat w)) ↔ ws1 = ws2 := by
  have hid : ∀ w : BitVec 8, BitVec.ofNat 8 (BitVec.toNat w) = w := by
    intro w
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp [hid]

theorem disjointSetSimp {α : Type} (x : α) (xs : List α) (s : Set α) :
    Disjoint {y | y ∈ ([] : List α)} s ∧
      (Disjoint {y | y ∈ x :: xs} s ↔ x ∉ s ∧ Disjoint {y | y ∈ xs} s) := by
  constructor
  · rw [Set.disjoint_iff]
    intro y hy
    obtain ⟨hy1, -⟩ := hy
    simp at hy1
  · rw [Set.disjoint_iff]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        exact h ⟨by simp, hx⟩
      · rw [Set.disjoint_iff]
        intro y hy
        obtain ⟨hy1, hy2⟩ := hy
        simp only [Set.mem_ofPred_eq] at hy1
        exact h ⟨by simp [hy1], hy2⟩
    · rintro ⟨hx, hrest⟩ y hy
      obtain ⟨hy1, hy2⟩ := hy
      simp only [Set.mem_ofPred_eq] at hy1
      rw [List.mem_cons] at hy1
      rcases hy1 with rfl | hy1
      · exact absurd hy2 hx
      · rw [Set.disjoint_iff] at hrest
        exact hrest ⟨hy1, hy2⟩

@[hol "HOL/src/pred_set/src/pred_setScript.sml" "PERMUTES"]
def holPermutes {α : Type} (f : α → α) (s : α → Prop) : Prop := holBij f s s

theorem iPermutes {α : Type} (s : Set α) : holPermutes id s := by
  unfold holPermutes holBij holInj holSurj
  refine ⟨⟨fun x h => h, fun x y _ heq => heq⟩, ⟨fun x h => h, ?_⟩⟩
  intro x hx
  exact ⟨x, hx, rfl⟩

private theorem fieldsAux_ne_nil (f : HolChar → Bool) (s : MlString) :
    ∀ (ss : List HolChar) (n len : Nat), fieldsAux f s ss n len ≠ [] := by
  intro ss n len
  induction len generalizing ss n with
  | zero => simp [fieldsAux]
  | succ len ih =>
    rw [fieldsAux]
    split
    · simp
    · exact ih _ _

theorem fieldsNeNil (P : HolChar → Bool) (ls : MlString) : fields P ls ≠ [] := by
  unfold fields
  exact fieldsAux_ne_nil P ls [] 0 (strlen ls)

end Flapjack
