import Flapjack.Misc.Tokens

namespace Flapjack.Basis.Pure.MlString
open Flapjack

noncomputable def fieldsHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => [[]]
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => [] :: fieldsHOL P r.tail
    | (a :: as, []) => [a :: as]
    | (a :: as, b :: bs) => (a :: as) :: fieldsHOL P (b :: bs)
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]
    simp
  · have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) _hsplit
    rw [hjoin]
    simp only [List.length_cons, List.length_append]
    omega

#check @fieldsHOL.induct
#print fieldsHOL.induct

end Flapjack.Basis.Pure.MlString
