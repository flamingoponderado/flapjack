import Flapjack.Basis.Pure.MlString.Split
import Flapjack.Misc.RichList

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

noncomputable def tokensHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => []
  | h :: t =>
    match hsplit : splitP P (h :: t) with
    | ([], r) => tokensHOL P r.tail
    | (a :: as, r) => (a :: as) :: tokensHOL P r
termination_by l => l.length
decreasing_by
  all_goals trace_state
  all_goals sorry

end Flapjack.Basis.Pure.MlString
