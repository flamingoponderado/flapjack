import Mathlib.Data.List.Basic
#print List.lookup_singleton
example (k n : Nat) (f : Nat → Bool) :
    List.lookup k [(n, f n)] = if (k == n) = true then some (f n) else none :=
  List.lookup_singleton
example (k n : Nat) (f : Nat → Bool) :
    List.lookup k (List.singleton (n, f n)) = if (k == n) = true then some (f n) else none :=
  List.lookup_singleton
