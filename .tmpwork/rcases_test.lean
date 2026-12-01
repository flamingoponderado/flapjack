import Flapjack.CakeParser.FromSexp.SexpLemmas
open Flapjack.CakeParser.FromSexp
open Flapjack.CakeParser.Sexp

example (l : List Sexp) (x : Sexp) (hx : x ∈ [Sexp.sym [110], Sexp.cons (Sexp.num 1) (Sexp.sym [105]), l]) :
    True := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
