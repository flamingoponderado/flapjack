import Flapjack

local macro "tac1" : tactic => `(tactic| exact hfoo)

example (hfoo : 1 = 1) : 1 = 1 := by tac1
