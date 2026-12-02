import Flapjack.Misc.ListEl

namespace Flapjack
example {K V : Type} [Nonempty K] [Nonempty V] (x : K × V) (l : List (K × V)) :
    holEl 0 (x :: l) = x := by
  simp only [holEl, holHd]

example {K V : Type} [Nonempty K] [Nonempty V] (x : K × V) (l : List (K × V)) :
    holEl 1 (x :: l) = holEl 0 l := by
  simp only [holEl, List.tail_cons]

example {K V : Type} (k : K) (f : V → V) (p : K × V) (l : List (K × V)) :
    afUpdKey k f (p :: l) = if k = p.1 then (k, f p.2) :: l else p :: afUpdKey k f l := by
  simp only [afUpdKey]

end Flapjack
