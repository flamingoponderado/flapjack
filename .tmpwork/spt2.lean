import Flapjack.Misc.Sptree
namespace Flapjack
example {α : Type} (t1 t2 : Spt α) (h : sptWf (.bn t1 t2) = true) : True := by
  simp [sptWf] at h
  trace_state
  trivial
end Flapjack
