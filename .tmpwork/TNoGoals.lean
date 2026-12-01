import Flapjack

example : True := by
  trivial
  exact True.intro

example (h : False) : True := by
  simp at h
  trivial
