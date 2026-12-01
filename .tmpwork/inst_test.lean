inductive Foo where
  | a : Foo
  | b : Nat → Foo

private instance : Nonempty Foo := ⟨.a⟩

def pick (l : List Foo) (n : Nat) : Foo := l.getD n .a

example (l : List Foo) : Nonempty Foo := inferInstance
