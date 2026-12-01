import Flapjack

local macro "t_simp" h:term : tactic => `(tactic| simp only [List.length_cons] at $h)
example (h : (1::[2]).length = 3) : True := by
  t_simp h
  trivial

local macro "t_rw" h:term : tactic => `(tactic| rw [$h])
example (h : 1 = 1) : 1 = 1 := by
  t_rw h

local macro "t_clear" h:ident : tactic => `(tactic| clear $h)
example (h : 1 = 1) : True := by
  t_clear h
  trivial
