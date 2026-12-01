import Flapjack.Misc.Sptree
open Flapjack
example : sptInsert 0 (1 : Nat) (.ln : Spt Nat) = .ls 1 := rfl
example : sptInsert 2 (1 : Nat) (.ln : Spt Nat) = .bn (sptInsert ((2 - 1) / 2) 1 .ln) .ln := by
  rw [sptInsert]
  simp
example (key : Nat) (value : Nat) : sptInsert key value (.ln : Spt Nat) =
    if key = 0 then .ls value
    else if key % 2 = 0 then .bn (sptInsert ((key - 1) / 2) value .ln) .ln
    else .bn .ln (sptInsert ((key - 1) / 2) value .ln) := rfl
