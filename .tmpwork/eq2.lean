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

example (h : HolChar) (t : List HolChar) (hp : newlineP h = true) :
    splitP newlineP (h :: t) = ([], h :: t) := by
  simp [splitP, hp]

example (h : HolChar) (t : List HolChar) (hp : newlineP h = true) :
    fieldsHOL newlineP (h :: t) = [] :: fieldsHOL newlineP t := by
  have hsp : splitP newlineP (h :: t) = ([], h :: t) := by simp [splitP, hp]
  rw [fieldsHOL, hsp]
  simp
