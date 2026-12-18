module

public import Flapjack.Compiler.Backend.ClosLang.GeneratedSize

@[expose] public section

/-!
# HOL `exp3_size` (`cakeml/compiler/backend/semantics/closPropsScript.sml`)

HOL's datatype-generated `exp3_size`, the size of an expression list, satisfies
`exp3_size xs = LENGTH xs + SUM (MAP exp_size xs)`.  Lean's `expListSizeHOL` is
the reviewed rendering of `exp3_size` (`ClosLang/GeneratedSize.lean`), so the
theorem is the same equation over it.
-/

namespace Flapjack.Compiler.Backend.ClosLang

/-- Original `exp3_size` (`closPropsScript.sml`): the generated list size is the
    length plus the sum of the element sizes. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "exp3_size"]
theorem expListSizeHOL_eq (es : List Exp) :
    expListSizeHOL es = es.length + (es.map expSizeHOL).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [expListSizeHOL, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Original `exp_size_MEM` (`closPropsScript.sml`): an expression occurring in
    an expression list, or in a recursive-function group, is strictly smaller
    than the generated HOL size of the list it occurs in. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "exp_size_MEM"]
theorem expSizeHOL_mem_lt :
    (∀ (e : Exp) (elist : List Exp), e ∈ elist → expSizeHOL e < expListSizeHOL elist) ∧
    (∀ (x : Nat) (e : Exp) (ealist : List (Nat × Exp)),
      (x, e) ∈ ealist → expSizeHOL e < expFunsSizeHOL ealist) := by
  constructor
  · intro e elist mem
    induction elist with
    | nil => simp at mem
    | cons y ys ih =>
        simp only [List.mem_cons] at mem
        simp only [expListSizeHOL]
        rcases mem with rfl | mem
        · omega
        · have bound := ih mem
          omega
  · intro x e ealist mem
    induction ealist with
    | nil => simp at mem
    | cons p ps ih =>
        obtain ⟨y, f⟩ := p
        simp only [List.mem_cons, Prod.mk.injEq] at mem
        simp only [expFunsSizeHOL]
        rcases mem with ⟨rfl, rfl⟩ | mem
        · omega
        · have bound := ih mem
          omega

end Flapjack.Compiler.Backend.ClosLang
