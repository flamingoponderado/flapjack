import Flapjack.Misc.Sptree
open Flapjack
#check @sptInsert.eq_def
#check @sptInsert.eq_1
#check @sptInsert.eq_2
example (key : Nat) (value : Nat) : sptInsert key value (.ln : Spt Nat) =
    if key = 0 then .ls value
    else if key % 2 = 0 then .bn (sptInsert ((key - 1) / 2) value .ln) .ln
    else .bn .ln (sptInsert ((key - 1) / 2) value .ln) := by
  rw [sptInsert.eq_1]
example (key : Nat) (value : Nat) : sptInsert key value (.ln : Spt Nat) =
    if key = 0 then .ls value
    else if key % 2 = 0 then .bn (sptInsert ((key - 1) / 2) value .ln) .ln
    else .bn .ln (sptInsert ((key - 1) / 2) value .ln) := by
  simp only [sptInsert]
