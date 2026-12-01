import Flapjack.Misc.Anub
import Flapjack.Misc.List
open Flapjack
#check @List.lookup
#check @List.lookup_cons
example {α β : Type} [DecidableEq α] (ls : List (α × β)) (k : α) : Option β := List.lookup ls k
