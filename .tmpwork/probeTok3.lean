import Flapjack.Basis.Pure.MlString.Split
import Flapjack.Misc.RichList

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

noncomputable def tokensHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => []
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => tokensHOL P r.tail
    | (a :: as, r) => (a :: as) :: tokensHOL P r
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]
    simp
  · have hjoin : h :: t = (a :: as) ++ r := splitP_join P (h :: t) (a :: as) r _hsplit
    rw [hjoin]
    simp only [List.length_cons, List.length_append]
    omega

private theorem tokensHOL_split_nil (P : HolChar → Bool) (h : HolChar) (t r : List HolChar)
    (hsp : splitP P (h :: t) = ([], r)) :
    tokensHOL P (h :: t) = tokensHOL P r.tail := by
  rw [tokensHOL, hsp]

private theorem tokensHOL_split_cons (P : HolChar → Bool) (h : HolChar) (t : List HolChar)
    (a : HolChar) (as r : List HolChar) (hsp : splitP P (h :: t) = (a :: as, r)) :
    tokensHOL P (h :: t) = (a :: as) :: tokensHOL P r := by
  rw [tokensHOL, hsp]

end Flapjack.Basis.Pure.MlString
