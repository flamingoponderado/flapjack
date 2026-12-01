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

end Flapjack.Basis.Pure.MlString
