inductive W where
  | word (a : Nat)

inductive V where
  | val (w : W)
  | r (f : Nat)
  | n (s : Nat)

def f : Option V → Nat
  | some (.val (.word a)) => a
  | _ => 0

example (x : Option V) : True := by
  cases x with
  | none => trivial
  | some v1 =>
      cases v1 with
      | val w1 =>
          cases w1 with
          | word addr1 =>
              cases (some addr1) with
              | none => trivial
              | some z =>
                  cases z with
                  | 0 => trivial
                  | k => trivial
      | r fields =>
          trivial
      | n nm =>
          trivial
