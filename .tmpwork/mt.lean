namespace Foo
def bar : Nat := 2
def baz : Nat := 3
end Foo

def myDef : Nat := 1

macro "runC" args:Lean.Parser.Tactic.simpLemma,* "using" h:Lean.Parser.Tactic.rwRule : tactic =>
  `(tactic| (
    simp only [myDef]
    rw [$h]
    simp [$args,*, myDef]))

example (e : Foo.bar = 2) (h : Foo.baz = 3) : Foo.bar = 2 := by
  runC Foo.bar, Foo.baz, h using e
