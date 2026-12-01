structure S where
  a : Nat
  b : Nat
  c : Nat

def x : S := { c := 3, a := 1, b := 2 }
example : x.a = 1 := rfl
