structure S where
  a : Nat
  b : Nat
  c : Nat

def p (s : S) : S := { s with a := 1, b := 2, c := 3 }
