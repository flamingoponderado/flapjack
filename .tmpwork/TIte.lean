import Flapjack

#check @ite_true
#check @ite_false
#check @if_pos
#check @if_neg

example {α : Type} (a b : α) : (if True then a else b) = a := by simp
