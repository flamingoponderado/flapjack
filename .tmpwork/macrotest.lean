def myDef : Nat := 1

macro "foo" h:ident args:term,* : tactic => `(tactic| (simp only [myDef]
  rw [$h]
  simp [$args,*]))

example (h : (1 : Nat) = 1) : myDef = 1 := by foo h myDef
