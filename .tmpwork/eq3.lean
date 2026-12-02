import Flapjack.Misc.Tokens
namespace Flapjack.Basis.Pure.MlString
open Flapjack
abbrev newlineP : HolChar → Bool := fun c => c = BitVec.ofNat 8 10
noncomputable def fieldsHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => [[]]
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => [] :: fieldsHOL P r.tail
    | (a :: as, []) => [a :: as]
    | (a :: as, _b :: bs) => (a :: as) :: fieldsHOL P bs
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]; simp
  · have hjoin : h :: t = (a :: as) ++ (_b :: bs) :=
      splitP_join P (h :: t) (a :: as) (_b :: bs) _hsplit
    rw [hjoin]; simp only [List.length_cons, List.length_append]; omega

theorem fieldsHOL_ne_nil (P : HolChar → Bool) (ls : List HolChar) :
    fieldsHOL P ls ≠ [] := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih => rw [fieldsHOL, hsplit]; simp
  | case3 h t a as hsplit => rw [fieldsHOL, hsplit]; simp
  | case4 h t a as b bs hsplit ih => rw [fieldsHOL, hsplit]; simp

noncomputable def splitlinesHOL (ls : List HolChar) : List (List HolChar) :=
  let lines := fieldsHOL newlineP ls
  if lines.getLast (fieldsHOL_ne_nil newlineP ls) = [] then lines.dropLast else lines

example (h : HolChar) (t : List HolChar) (hp : newlineP h = true) :
    splitlinesHOL (h :: t) = [] :: splitlinesHOL t := by
  have hstep : fieldsHOL newlineP (h :: t) = [] :: fieldsHOL newlineP t := by
    have hsp : splitP newlineP (h :: t) = ([], h :: t) := by simp [splitP, hp]
    rw [fieldsHOL, hsp]
    simp
  unfold splitlinesHOL
  simp only [hstep]
  obtain ⟨x, xs, hX⟩ : ∃ x xs, fieldsHOL newlineP t = x :: xs := by
    cases hv : fieldsHOL newlineP t with
    | nil => exact absurd hv (fieldsHOL_ne_nil newlineP t)
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [hX]
  split <;> simp_all
